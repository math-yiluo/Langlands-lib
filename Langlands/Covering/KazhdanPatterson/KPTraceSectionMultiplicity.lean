import Langlands.Covering.KazhdanPatterson.KPTraceSectionExpansion
import Langlands.Covering.KazhdanPatterson.KPSectionFiniteTrace
import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
import Langlands.Covering.KazhdanPatterson.CoverUniformAdmissibility
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Category.Twist
import Langlands.Representation.Unramified.SphericalSpectrumExistenceProof

/-! # Spherical multiplicities in the regular determinant expansion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace Langlands.KazhdanPatterson.KPTracePlace
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands CharZeroLocalField BaseChange
open Unramified Correspondence
open scoped Classical
open private exists_oppositeTuple from Langlands.BaseChange.WeylSphericalTraceReplacement
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

theorem card_powerClasses (hn1 : LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1) :
    Fintype.card p.PowerClasses = n * n := by
  have h := (kpLocalUnitPowerIndex p.F n p.hn).2.2.2
  rw [((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).card_rootsOfUnity,
    hn1, div_one] at h
  rw [← Nat.card_eq_fintype_card]
  exact_mod_cast h

def detTwist (a : p.Term) (χ : p.PowerDual) : KPGenuineSmoothRep.{0,0} p.G p.D.topology p.ε :=
  ⟨a.L.obj.twist (χ.comp p.detClass) (p.detClass_open χ), p.detClass_genuine a χ⟩

theorem detTwist_irreducible (a : p.Term) (χ : p.PowerDual) : (p.detTwist a χ).obj.IsIrreducible :=
  (isIrreducible_twist_iff (χ.comp p.detClass) a.L.obj.representation).mpr a.hi

variable (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn)
  (hnp : n.Coprime (residueChar p.F)) {u : p.Fˣ}

theorem sectionExponents_bound (hu : ValuativeRel.valuation p.F (u : p.F) < 1) :
    ∃ d : ℕ, ∀ a : p.Term, (p.sectionExponents hD hnp hu a).card ≤ d := by
  obtain ⟨d, hd⟩ := cover_uniformAdmissibility p.G p.D p.hn (kpLiftedUpperIwahori p.G p.D)
  refine ⟨∑ _ : p.PowerDual, d, fun a => ?_⟩
  rw [sectionExponents, Multiset.card_sum]
  apply Finset.sum_le_sum
  intro χ _
  exact (card_kpSectionCellExponents_le hD hnp p.H c p.diagonal hu (p.detTwist a χ).obj
    (p.detClass_admissible a χ)).trans (Module.finrank_le_of_rank_le
      (hd _ _ (p.detClass_admissible a χ).1 (p.detTwist_irreducible a χ)))

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : PadicField.{0} ℓ) (e : E.Carrier ≃+* p.F)
  (he : Continuous e) (he' : Continuous e.symm)

/-- Number of determinant twists with the indicated spherical parameter. -/
def sectionMultiplicity (u : p.Fˣ) (s : Eigenvalues (r+1)) (a : p.Term) : ℕ :=
  ∑ χ : p.PowerDual, if kpSectionSpectrum hD E (p.detTwist a χ) u p.ν
    (p.detClass_admissible a χ) = some s then 1 else 0

include he he' in
theorem projection_sectionExponents (hn1 : LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1)
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u) (hg : HasKPStandardGenerators p.F r u)
    (z : Fin (r+1) → ℂˣ) (ho : IsOppositeWeightOrder z) (a : p.Term) :
    kpCellProjection z (p.sectionExponents hD hnp hu.1 a) =
      (p.sectionMultiplicity hD E u (Eigenvalues.ofTuple z) a : ℂ) := by
  rw [kpCellProjection, sectionExponents, Multiset.count_sum', Nat.cast_sum, Finset.sum_div,
    sectionMultiplicity, Nat.cast_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  change (kpSectionCellCount hD p.H c p.diagonal hnp hu.1 (p.detTwist a χ).obj
    (p.detClass_admissible a χ) z : ℂ) / kpWeylCount z = _
  rw [kpSectionCellCount_eq hD p.hζ hn1 (fun t => Subtype.ext t.property)
    p.H c p.hH p.diagonal hu E e he he' (p.detTwist a χ) hnp hg z ho p.ν
    (p.detClass_admissible a χ) (p.detTwist_irreducible a χ)]
  split
  · rw [Nat.cast_one, div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero z))]
  · simp

/-- A single ordered tuple gives one on the spherical source and a natural
multiplicity on every genuine term. All exponent lists have a common bound. -/
def SectionMultiplicityStatement : Prop :=
  ∀ (D : IsKPNormalizedIntegralSplitData p.G p.D p.hn) (t : n.Coprime (residueChar p.F)),
    LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1 →
    ∀ (k : ℕ) [Fact k.Prime] (B : PadicField.{0} k) (f : B.Carrier ≃+* p.F)
      (hf : Continuous f) (hf' : Continuous f.symm),
    Fintype.card p.PowerClasses = n * n ∧
    ∃ (v : p.Fˣ) (hv : IsUniformizingElement (ValuativeRel.valuation p.F) v) (d : ℕ),
      (∀ a, (p.sectionExponents D t hv.1 a).card ≤ d) ∧
      ∀ A : AutomorphicObject.{0,0} B r.succPNat,
      fixedVectors A.obj.representation (sphericalSubgroup B r) ≠ ⊥ →
      ∃ z : Fin (r+1) → ℂˣ, IsOppositeWeightOrder z ∧ HasSphericalSpectrum B A (Eigenvalues.ofTuple z) ∧
        (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ p.Lin V) (hπ : IsAdmissible π),
          Representation.Equiv (kpCellOrdinaryModel B A f hf hf') π →
          kpCellProjection z (kpCellExponents hv.1 π hπ) = 1) ∧
        ∀ a, kpCellProjection z (p.sectionExponents D t hv.1 a) =
          (p.sectionMultiplicity D B v (Eigenvalues.ofTuple z) a : ℂ)

theorem sectionMultiplicity_spec : p.SectionMultiplicityStatement := by
  intro D t hn1 k _ B f hf hf'
  obtain ⟨v, hv, hg⟩ := exists_kpStandardGenerators p.F r
  obtain ⟨d, hd⟩ := p.sectionExponents_bound D t hv.1
  refine ⟨p.card_powerClasses hn1, v, hv, d, hd, fun A hA => ?_⟩
  obtain ⟨s, hs⟩ := sphericalSpectrumExistence k B r A hA
  obtain ⟨z, rfl, ho⟩ := exists_oppositeTuple s
  refine ⟨z, ho, hs, ?_, p.projection_sectionExponents D t B f hf hf' hn1 hv hg z ho⟩
  intro V _ _ π hπ eπ
  rw [kpCellProjection_linear B f hf hf' A π hπ eπ hv.1 (ord_eq_one_of_isUniformizingElement hv) ho,
    ite_eq_left hs]

end Langlands.KazhdanPatterson.KPTracePlace
