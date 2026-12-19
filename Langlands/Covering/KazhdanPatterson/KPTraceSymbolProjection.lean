import Langlands.Covering.KazhdanPatterson.KPTraceSymbolExpansion
import Langlands.Covering.KazhdanPatterson.KPTraceSectionMultiplicity

/-! # Spherical projection of the normalized section comparison -/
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
open NormalizedTwoCocycle.Extension (projection)
local notation "N" => kpCenterDegree (r+1) n c

variable (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn)
  (hnp : n.Coprime (residueChar p.F)) {u : p.Fˣ}

theorem symbolExponents_bound (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u) :
    ∃ d : ℕ, ∀ a : p.Term, (p.symbolExponents hD hnp hu a).card ≤ d := by
  obtain ⟨d, hd⟩ := cover_uniformAdmissibility p.G p.D p.hn (kpLiftedUpperIwahori p.G p.D)
  refine ⟨∑ _ : Fin N, d, fun a => ?_⟩
  rw [symbolExponents, Multiset.card_sum]
  apply Finset.sum_le_sum
  intro j _
  let χ := p.symbolClass u ^ j.val
  exact (card_kpSectionCellExponents_le hD hnp p.H c p.diagonal hu.1 (p.detTwist a χ).obj
    (p.detClass_admissible a χ)).trans (Module.finrank_le_of_rank_le
      (hd _ _ (p.detClass_admissible a χ).1 (p.detTwist_irreducible a χ)))

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : PadicField.{0} ℓ) (e : E.Carrier ≃+* p.F)
  (he : Continuous e) (he' : Continuous e.symm)

/-- Count spectral matches with their indices in a single center-degree period. -/
def symbolMultiplicity (u : p.Fˣ) (s : Eigenvalues (r+1)) (a : p.Term) : ℕ :=
  ∑ j : Fin N, if kpSectionSpectrum hD E (p.detTwist a (p.symbolClass u ^ j.val)) u p.ν
    (p.detClass_admissible a _) = some s then 1 else 0

include he he' in
theorem projection_symbolExponents (hn1 : LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1)
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u) (hg : HasKPStandardGenerators p.F r u)
    (z : Fin (r+1) → ℂˣ) (ho : IsOppositeWeightOrder z) (a : p.Term) :
    kpCellProjection z (p.symbolExponents hD hnp hu a) =
      (p.symbolMultiplicity hD E u (Eigenvalues.ofTuple z) a : ℂ) := by
  rw [kpCellProjection, symbolExponents, Multiset.count_sum', Nat.cast_sum, Finset.sum_div,
    symbolMultiplicity, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let χ := p.symbolClass u ^ j.val
  change (kpSectionCellCount hD p.H c p.diagonal hnp hu.1 (p.detTwist a χ).obj
    (p.detClass_admissible a χ) z : ℂ) / kpWeylCount z = _
  rw [kpSectionCellCount_eq hD p.hζ hn1 (fun t => Subtype.ext t.property)
    p.H c p.hH p.diagonal hu E e he he' (p.detTwist a χ) hnp hg z ho p.ν
    (p.detClass_admissible a χ) (p.detTwist_irreducible a χ)]
  split
  · rw [Nat.cast_one, div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero z))]
  · simp

/-- The support restrictions imposed at a regular comparison place. -/
def RegularMatch (x : p.Test) : Prop :=
  p.Matches x ∧ (∀ g, x.1 g ≠ 0 → IsRegularSemisimple (g ^ n)) ∧
    (∀ g, x.2 g ≠ 0 → g ∈ determinantPowerPreimage p.G n ∧ IsRegularSemisimple (projection p.G g))

/-- A uniformly bounded family with integral projection at an ordinary tuple. -/
def HasRegularProjection (L : p.Test → ℂ) : Prop :=
  ∃ (m : Option p.Term → Multiset (Fin (r+1) → ℂˣ)) (d : ℕ) (z : Fin (r+1) → ℂˣ)
    (k : p.Term → ℕ) (b : ℂ),
    (∀ i, (m i).card ≤ d) ∧ kpCellProjection z (m none) = 1 ∧
    (∀ a, kpCellProjection z (m (some a)) = k a) ∧ b ≠ 0 ∧
    ∀ w : StrictWeight (r+1), ∃ x : p.Test, p.RegularMatch x ∧
      L x = b * kpCellCharacterSum (m none) w ∧
      ∀ a, p.cover a x = b * kpCellCharacterSum (m (some a)) w

def SymbolProjectionStatement : Prop :=
  IsKPNormalizedIntegralSplitData p.G p.D p.hn → n.Coprime (residueChar p.F) →
  LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1 →
  ∀ (l : ℕ) [Fact l.Prime] (B : PadicField.{0} l) (f : B.Carrier ≃+* p.F)
    (hf : Continuous f) (hf' : Continuous f.symm) (A : AutomorphicObject.{0,0} B r.succPNat),
    fixedVectors A.obj.representation (sphericalSubgroup B r) ≠ ⊥ →
    p.HasRegularProjection (fun x => p.factor * Character.distribution p.μ
      (kpCellOrdinaryModel B A f hf hf') (kpCellOrdinaryModel_admissible B A f hf hf') x.1)

theorem symbolProjection : p.SymbolProjectionStatement := by
  intro D t hn1 l _ B f hf hf' A hA
  obtain ⟨v, hv, hg⟩ := exists_kpStandardGenerators p.F r
  obtain ⟨d, hd⟩ := p.symbolExponents_bound D t hv
  obtain ⟨s, hs⟩ := sphericalSpectrumExistence l B r A hA
  obtain ⟨z, rfl, ho⟩ := exists_oppositeTuple s
  let π := kpCellOrdinaryModel B A f hf hf'
  have hπ := kpCellOrdinaryModel_admissible B A f hf hf'
  let m := kpCellExponents hv.1 π hπ
  refine ⟨fun i => i.elim m (p.symbolExponents D t hv), max m.card d, z,
    p.symbolMultiplicity D B v (Eigenvalues.ofTuple z), p.factor * p.sectionVolume, ?_, ?_,
    p.projection_symbolExponents D t B f hf hf' hn1 hv hg z ho, ?_, ?_⟩
  · rintro (_ | a)
    · exact le_max_left _ _
    · exact le_trans (hd a) (le_max_right _ _)
  · change kpCellProjection z (kpCellExponents hv.1 π hπ) = 1
    rw [kpCellProjection_linear B f hf hf' A π hπ (Representation.Equiv.refl π) hv.1
      (ord_eq_one_of_isUniformizingElement hv) ho, ite_eq_left hs]
  · have hf0 : p.factor = (N : ℂ)⁻¹ := by
      rw [factor, hn1, kpCharacterLiftConstant_of_tame c hn1, Complex.ofReal_one, one_pow,
        one_mul, Complex.ofReal_natCast]
    rw [hf0]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr
      (Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd (r+1) n c) (NeZero.pos n)).ne')) p.sectionVolume_ne_zero
  · intro w
    have h := p.symbolExpansion D t hn1 hv w
    exact ⟨p.sectionPair (uniformizerDiagonal v w.val), p.regularSection D t _ (kpCell_strict hv.1 w),
      h.2.1 _ π hπ, h.2.2⟩

end Langlands.KazhdanPatterson.KPTracePlace
