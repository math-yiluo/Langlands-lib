import Langlands.BaseChange.EllipticTraceRigidityReduction
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.EllipticNormCriterion
import Langlands.BaseChange.EllipticTransfer

/-! # Elliptic norm tests detecting supercuspidal representations

A supercuspidal character is nonzero on tests supported on the regular elliptic elements
with determinant in any open subgroup of finite index. For a cyclic field extension, the
norm subgroup gives an elliptic test with an elliptically supported transfer.
-/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory
open Langlands.FiniteRep.AbelianNormalBrauer
open scoped BigOperators IsMulCommutative

universe u v uV

section CentralCharacter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Central translation recovers the part of a vanishing trace sum with a prescribed
central character. -/
private theorem sum_trace_with_centralCharacter_eq_zero
    (μ : Measure G) [μ.IsHaarMeasure] {I : Type*} [Fintype I]
    (ρ : I → Representation ℂ G V) (hρ : ∀ i, IsAdmissible (ρ i))
    (ω : I → Subgroup.center G →* ℂˣ) (hω : ∀ i, HasCentralCharacterRep (ρ i) (ω i))
    (ω₀ : Subgroup.center G →* ℂˣ) [DecidableEq (Subgroup.center G →* ℂˣ)]
    (f : SchwartzBruhat G)
    (h : ∀ z : Subgroup.center G,
      ∑ i, Character.distribution μ (ρ i) (hρ i)
        (Hecke.TestFunction.leftTranslate (z : G) f) = 0) :
    ∑ i : {i // ω i = ω₀}, Character.distribution μ (ρ i.1) (hρ i.1) f = 0 := by
  classical
  let char (χ : Subgroup.center G →* ℂˣ) : Subgroup.center G →* ℂ := (Units.coeHom ℂ).comp χ
  let a (i : I) := Character.distribution μ (ρ i) (hρ i) f
  let span := Finsupp.linearCombination ℂ
    (fun χ : Subgroup.center G →* ℂ => (χ : Subgroup.center G → ℂ))
  have he : span (∑ i, Finsupp.single (char (ω i)) (a i)) = span 0 := by
    ext z
    simp only [span, map_sum, map_zero, Finsupp.linearCombination_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hz := h z
    simp_rw [distribution_leftTranslate_of_scalar μ (ρ _) (hρ _) (z : G) _ (hω _ z)] at hz
    simpa only [char, MonoidHom.comp_apply, Units.coeHom_apply, a, mul_comm] using hz
  have hzero :=
    (linearIndependent_monoidHom (Subgroup.center G) ℂ).finsuppLinearCombination_injective he
  have hchar : Function.Injective char := fun χ ψ e =>
    MonoidHom.ext fun z => Units.ext (DFunLike.congr_fun e z)
  have hcoeff := DFunLike.congr_fun hzero (char ω₀)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hchar.eq_iff, Finsupp.coe_zero] at hcoeff
  have hsub : (∑ i : {i // ω i = ω₀}, a i.1) =
      ∑ i ∈ Finset.univ.filter (fun i => ω i = ω₀), a i := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
  change (∑ i : {i // ω i = ω₀}, a i.1) = 0
  rw [hsub, Finset.sum_filter]
  exact hcoeff

end CentralCharacter

/-- An irreducible supercuspidal representation has nonzero trace on some regularly
elliptically supported test whose determinant lies in the prescribed open subgroup of finite
index. -/
def SupercuspidalEllipticDeterminantTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (H : Subgroup Fˣ), IsOpen (H : Set Fˣ) → H.FiniteIndex →
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π),
      π.IsIrreducible →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
        ∃ f : SchwartzBruhat (GeneralLinear n F),
          IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
          (∀ g : GeneralLinear n F, f g ≠ 0 → GeneralLinear.determinant g ∈ H) ∧
          Character.distribution μ π hπ.1 f ≠ 0

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite character averaging and the supercuspidal pseudo-coefficient detect a nonzero
trace on the determinant subgroup. -/
theorem supercuspidalEllipticDeterminantTest : SupercuspidalEllipticDeterminantTestStatement.{u, uV} := by
  classical
  intro F _ _ _ _ _ n hn
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro H hH hfin V _ _ π hπ hi μ _
  by_contra hallex
  have := hfin
  let Q := Fˣ ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let : IsMulCommutative Q := IsMulCommutative.of_comm (mul_comm (G := Q))
  let : DiscreteTopology Q := QuotientGroup.discreteTopology hH
  let q := QuotientGroup.mk' H
  let d : GeneralLinear n F →* Q := q.comp GeneralLinear.determinant
  have hd : Continuous d :=
    QuotientGroup.continuous_mk.comp Matrix.GeneralLinearGroup.continuous_det
  have hdet (g : GeneralLinear n F) : d g = 1 ↔ GeneralLinear.determinant g ∈ H :=
    QuotientGroup.eq_one_iff _
  have hc : IsClopen {g | d g = 1} := (isClopen_discrete ({1} : Set Q)).preimage hd
  let D := Q →* ℂˣ
  let : Fintype D := charFintype (A := Q)
  have hloc (χ : D) : IsLocallyConstant (fun g => (χ (d g) : ℂ)) :=
    (IsLocallyConstant.of_discrete (fun x : Q => (χ x : ℂ))).comp_continuous hd
  have hopen (χ : D) : IsOpen ((χ.comp d).ker : Set (GeneralLinear n F)) :=
    ((IsLocallyConstant.of_discrete (χ : Q → ℂˣ)).comp_continuous hd).isOpen_fiber 1
  let ρ (χ : D) := twist (χ.comp d) π
  have hρ (χ : D) : IsAdmissible (ρ χ) := (isAdmissible_twist_iff _ π (hopen χ)).mpr hπ.1
  have hiρ (χ : D) : (ρ χ).IsIrreducible := (isIrreducible_twist_iff _ π).mpr hi
  have hzero (f : SchwartzBruhat (GeneralLinear n F)) (hf : IsEllipticSupported f) :
      ∑ χ : D, Character.distribution μ (ρ χ) (hρ χ) f = 0 := by
    have hcut (g : GeneralLinear n F) (hg : ConcordanceLocalization.cutoff hc f g ≠ 0) :
        f g ≠ 0 ∧ d g = 1 := by
      have hm : g ∈ Function.support (ConcordanceLocalization.cutoff hc f) := hg
      rw [ConcordanceLocalization.support_cutoff] at hm
      exact hm
    have h : Character.distribution μ π hπ.1 (ConcordanceLocalization.cutoff hc f) = 0 := by
      by_contra hne
      exact hallex ⟨ConcordanceLocalization.cutoff hc f, fun g hg => hf g (hcut g hg).1,
        fun g hg => (hdet g).mp (hcut g hg).2, hne⟩
    change (∑ χ : D, Character.distribution μ (twist (χ.comp d) π) (hρ χ) f) = 0
    rw [sum_distribution_twists (G := GeneralLinear n F) (V := V) (Q := Q)
      d hc hloc μ π hπ.1 hρ f, h, mul_zero]
  choose ω _ hω using fun χ : D => (admissibleSchur_centralCharacter (ρ χ) (hρ χ) (hiρ χ)).exists
  have hρone : ρ 1 = π := by
    ext g x
    change ((1 : ℂˣ) : ℂ) • π g x = π g x
    simp
  let ω₀ := ω 1
  have hω₀ : HasCentralCharacterRep π ω₀ := hρone ▸ hω 1
  let J := {χ : D // ω χ = ω₀}
  have hfilt (f : SchwartzBruhat (GeneralLinear n F)) (hf : IsEllipticSupported f) :
      ∑ j : J, Character.distribution μ (ρ j.1) (hρ j.1) f = 0 :=
    sum_trace_with_centralCharacter_eq_zero μ ρ hρ ω hω ω₀ f fun z =>
      hzero _ fun g hg => by
        have hg' : IsRegularElliptic ((z : GeneralLinear n F)⁻¹ * g) := hf _ hg
        simpa using isRegularElliptic_center_mul hg' z
  obtain ⟨f₀, hf₀, hone, hother⟩ :=
    supercuspidalEllipticPseudoCoefficient.{u, uV, uV} F n hn π hπ hi ω₀ hω₀ μ
  have hsum := ellipticTraceDetermination.{u, u, uV} F n hn μ J (fun _ => V)
    (fun j => ρ j.1) (fun j => hρ j.1) (fun j => hiρ j.1) (fun _ => 1)
    (fun f hf => by simpa only [one_mul] using hfilt f hf) f₀ hf₀
  let p (j : J) : Prop := Nonempty ((ρ j.1).Equiv π)
  have hval (j : J) :
      Character.distribution μ (ρ j.1) (hρ j.1) f₀ = if p j then 1 else 0 := by
    by_cases hj : p j
    · rw [ite_eq_left hj, Character.distribution_eq_of_equiv μ (hρ j.1) hπ.1 hj.some, hone]
    · have hωj : HasCentralCharacterRep (ρ j.1) ω₀ :=
        Eq.mp (congrArg (fun ω' => HasCentralCharacterRep (ρ j.1) ω') j.2) (hω j.1)
      rw [ite_eq_right hj]
      exact hother (ρ j.1) (hρ j.1) (hiρ j.1) hωj (not_nonempty_iff.mp hj)
  simp only [one_mul, hval, Finset.sum_boole] at hsum
  have hpos : 0 < (Finset.univ.filter fun j : J => p j).card := by
    refine Finset.card_pos.mpr ⟨⟨1, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change Nonempty ((ρ 1).Equiv π)
    rw [hρone]
    exact ⟨Representation.Equiv.refl π⟩
  exact (show ((Finset.univ.filter fun j : J => p j).card : ℂ) ≠ 0 by
    exact_mod_cast hpos.ne') hsum

/-- At a cyclic extension of nonarchimedean local fields, an irreducible supercuspidal
representation has a nonzero trace on a norm-supported elliptic test with a concordant
twisted elliptic test. -/
def SupercuspidalEllipticNormTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    IsCyclicAlgebra σ l → 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π),
      π.IsIrreducible →
      ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
        (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure],
        ∃ (f : SchwartzBruhat (GeneralLinear n F)) (φ : SchwartzBruhat (GeneralLinear n E)),
          IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
          IsSigmaEllipticSupported σ l (φ : GeneralLinear n E → ℂ) ∧
          AreConcordant σ l μF μE (φ : GeneralLinear n E → ℂ) (f : GeneralLinear n F → ℂ) ∧
          (∀ g : GeneralLinear n F, f g ≠ 0 →
            GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : E →* F)).range) ∧
          Character.distribution μF π hπ.1 f ≠ 0

/-- Apply the determinant-subgroup test to the norm subgroup. Norm recognition on the
elliptic set then permits elliptic transfer. -/
theorem supercuspidalEllipticNormTest : SupercuspidalEllipticNormTestStatement.{u, v, uV} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hσ hn
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro V _ _ π hπ hi μF hμF μE hμE
  obtain ⟨hopen, hfin⟩ := hσ.normRange_isOpen_finiteIndex
  obtain ⟨f, hf, hdet, hne⟩ := supercuspidalEllipticDeterminantTest F n hn _ hopen hfin π hπ hi μF
  have hnrm : VanishesOffNorms σ l μF (f : GeneralLinear n F → ℂ) :=
    vanishesOffNorms_of_isNorm_support hσ μF fun g hg =>
      (ellipticNormCriterion F E σ l n hσ g (hf g hg)).mpr (hdet g hg)
  obtain ⟨φ, hφ, hmatch⟩ :=
    (ellipticTransfer F E σ l n hσ μF μE hμF hμE).2 f hf hnrm
  exact ⟨f, φ, hf, hφ, hmatch, hdet, hne⟩

end Langlands.BaseChange
