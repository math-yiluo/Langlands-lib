import Langlands.Shimura.PEL.HarrisInfinitesimalEquivalence
import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicity
import Langlands.Shimura.PEL.HarrisGKDeterminationProof
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # Infinitesimal equivalence in the Harris spectral sum -/

noncomputable section

open Algebra NumberField Langlands.Archimedean MeasureTheory
open scoped BigOperators TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h j a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U}

attribute [local instance 100] LieRing.ofAssociativeRing

section Multiplicity

variable {P : RealRepresentation.{u,v,w,h} D C} {Q : RealRepresentation.{u,v,w,j} D C}

private def precomposeIntertwiner
    (e : P.finitePart.toSubmodule →ₗ[ℂ] Q.finitePart.toSubmodule)
    (hK : ∀ k x, e (P.compactAction k x) = Q.compactAction k (e x))
    (hL : ∀ X x, e (P.lie X x) = Q.lie X (e x)) :
    automorphicMultiplicitySpace D C Q π →ₗ[ℂ] automorphicMultiplicitySpace D C P π where
  toFun Ψ := ⟨(Ψ : _ →ₗ[ℂ] _) ∘ₗ e.rTensor U, by
    obtain ⟨hΨK, hΨL, hΨf⟩ := Ψ.property
    refine ⟨fun k => TensorProduct.ext' fun x y => ?_,
      fun X => TensorProduct.ext' fun x y => ?_,
      fun g => TensorProduct.ext' fun x y => ?_⟩
    · simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hK] using
        LinearMap.congr_fun (hΨK k) (e x ⊗ₜ[ℂ] y)
    · simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hL] using
        LinearMap.congr_fun (hΨL X) (e x ⊗ₜ[ℂ] y)
    · simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] using
        LinearMap.congr_fun (hΨf g) (e x ⊗ₜ[ℂ] y)⟩
  map_add' Ψ Ξ := Subtype.ext (LinearMap.add_comp _ _ _).symm
  map_smul' c Ψ := Subtype.ext (LinearMap.smul_comp _ _ _).symm

/-- A compact-finite intertwining equivalence preserves Harris multiplicity, including
between real Hilbert realizations in different universes. -/
theorem automorphicMultiplicity_eq_of_finitePartEquiv
    (e : P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule)
    (hK : ∀ k x, e (P.compactAction k x) = Q.compactAction k (e x))
    (hL : ∀ X x, e (P.lie X x) = Q.lie X (e x)) :
    automorphicMultiplicity D C P π = automorphicMultiplicity D C Q π := by
  let forward := precomposeIntertwiner (π := π) e.toLinearMap hK hL
  let inverse := precomposeIntertwiner (π := π) e.symm.toLinearMap
    (fun k x => e.injective (by
      change e (e.symm (Q.compactAction k x)) = e (P.compactAction k (e.symm x))
      simpa only [e.apply_symm_apply] using (hK k (e.symm x)).symm))
    (fun X x => e.injective (by
      change e (e.symm (Q.lie X x)) = e (P.lie X (e.symm x))
      simpa only [e.apply_symm_apply] using (hL X (e.symm x)).symm))
  let b : automorphicMultiplicitySpace D C Q π ≃ₗ[ℂ] automorphicMultiplicitySpace D C P π :=
    { forward with
      invFun := inverse
      left_inv := fun Ψ => Subtype.ext (TensorProduct.ext' fun x y => by
        change Ψ.val (e (e.symm x) ⊗ₜ[ℂ] y) = Ψ.val (x ⊗ₜ[ℂ] y)
        rw [e.apply_symm_apply])
      right_inv := fun Ψ => Subtype.ext (TensorProduct.ext' fun x y => by
        change Ψ.val (e.symm (e x) ⊗ₜ[ℂ] y) = Ψ.val (x ⊗ₜ[ℂ] y)
        rw [e.symm_apply_apply]) }
  exact b.symm.finrank_eq

end Multiplicity

variable {P Q : RealRepresentation.{u,v,w,h} D C}

/-- Infinitesimally equivalent real representations give the same Harris multiplicity
for a fixed finite adelic representation. -/
theorem RealRepresentation.IsInfinitesimallyEquivalent.automorphicMultiplicity_eq
    (hPQ : P.IsInfinitesimallyEquivalent Q) :
    automorphicMultiplicity D C P π = automorphicMultiplicity D C Q π := by
  obtain ⟨e, hK, hL⟩ := hPQ
  exact automorphicMultiplicity_eq_of_finitePartEquiv e hK hL

/-- In the positive-multiplier range, a common irreducible Harris module identifies
two unitary realizations with the same central character. -/
theorem RealRepresentation.IsInfinitesimallyEquivalent.isEquivalent_of_irreducibleGKModule
    (hPQ : P.IsInfinitesimallyEquivalent Q)
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hP : P.IsUnitaryOnNormOne) (hQ : Q.IsUnitaryOnNormOne)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχP : HasCentralCharacter D.rationalInvolution P.linearAction χ)
    (hχQ : HasCentralCharacter D.rationalInvolution Q.linearAction χ)
    (hirr : IsIrreducibleGKModule P.compactAction P.lie) :
    P.IsEquivalent Q := by
  obtain ⟨e, hK, hL⟩ := hPQ
  rcases harrisGKDetermination D C P Q hP hQ χ hχP hχQ
      P.finitePart.toSubmodule P.compactAction P.lie P.isGKModule hirr
      LinearMap.id Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl)
      e.toLinearMap e.injective hK hL with heq | ⟨b, hb⟩
  · exact heq
  · refine ⟨b, fun g x => ?_⟩
    have hpos : 0 < (multiplier D.rationalInvolution g : ℝ) :=
      D.realMultiplier_positive C hrank g
    simpa [multiplierSign, hpos] using hb g x

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Two finite spectral lists give the same weighted trace when they contain the same
infinitesimal classes of nonzero multiplicity and dual infinitesimal character. An
irreducible module in the first list identifies the full real action at each match. -/
theorem sum_automorphicMultiplicity_mul_trace_eq_of_infinitesimalCoverage
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ι → RealRepresentation.{u,v,w,h} D C)
    (T : κ → RealRepresentation.{u,v,w,h} D C)
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    {χ : Subgroup.center G →* ℂˣ}
    (hS : ∀ i, (S i).IsUnitaryOnNormOne ∧ HasCentralCharacter σ (S i).linearAction χ)
    (hT : ∀ j, (T j).IsUnitaryOnNormOne ∧ HasCentralCharacter σ (T j).linearAction χ)
    (hirr : ∀ i, IsIrreducibleGKModule (S i).compactAction (S i).lie)
    (hsepS : Pairwise fun i k => ¬ (S i).IsInfinitesimallyEquivalent (S k))
    (hsepT : Pairwise fun j k => ¬ (T j).IsInfinitesimallyEquivalent (T k))
    (hST : ∀ i, HasDualInfinitesimalCharacter D C ρ (S i) →
      automorphicMultiplicity D C (S i) π ≠ 0 → ∃ j, (S i).IsInfinitesimallyEquivalent (T j))
    (hTS : ∀ j, HasDualInfinitesimalCharacter D C ρ (T j) →
      automorphicMultiplicity D C (T j) π ≠ 0 → ∃ i, (S i).IsInfinitesimallyEquivalent (T j))
    {μ : Measure G₁} {f : G → ℂ}
    (hzero : ∀ V : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ V.linearAction χ →
      ¬ HasDualInfinitesimalCharacter D C ρ V → V.HasTrace μ f 0)
    {sTrace : ι → ℂ} {tTrace : κ → ℂ}
    (hsTrace : ∀ i, (S i).HasTrace μ f (sTrace i))
    (htTrace : ∀ j, (T j).HasTrace μ f (tTrace j)) :
    ∑ i, (automorphicMultiplicity D C (S i) π : ℂ) * sTrace i =
      ∑ j, (automorphicMultiplicity D C (T j) π : ℂ) * tTrace j := by
  classical
  let active (V : RealRepresentation.{u,v,w,h} D C) : Prop :=
    HasDualInfinitesimalCharacter D C ρ V ∧ automorphicMultiplicity D C V π ≠ 0
  let s : Finset ι := Finset.univ.filter fun i => active (S i)
  let t : Finset κ := Finset.univ.filter fun j => active (T j)
  have hs (i : ι) : i ∈ s ↔ active (S i) := by simp [s]
  have ht (j : κ) : j ∈ t ↔ active (T j) := by simp [t]
  have eqv (i j) (hm : (S i).IsInfinitesimallyEquivalent (T j)) :
      (S i).IsEquivalent (T j) :=
    hm.isEquivalent_of_irreducibleGKModule hrank (hS i).1 (hT j).1 (hS i).2 (hT j).2 (hirr i)
  have active_iff (i j) (hm : (S i).IsInfinitesimallyEquivalent (T j)) :
      active (S i) ↔ active (T j) := by
    have hmult := hm.automorphicMultiplicity_eq (π := π)
    have hdual := (eqv i j hm).hasDualInfinitesimalCharacter_iff ρ
    exact and_congr hdual (by rw [hmult])
  have inactive_zero (V : RealRepresentation.{u,v,w,h} D C)
      (hc : HasCentralCharacter σ V.linearAction χ) (z : ℂ) (hz : V.HasTrace μ f z)
      (ha : ¬ active V) : (automorphicMultiplicity D C V π : ℂ) * z = 0 := by
    by_cases hdual : HasDualInfinitesimalCharacter D C ρ V
    · have hmult : automorphicMultiplicity D C V π = 0 := not_ne_iff.mp fun hm => ha ⟨hdual, hm⟩
      simp [hmult]
    · rw [RealRepresentation.hasTrace_unique hz (hzero V hc hdual), mul_zero]
  have restrictS :
      ∑ i ∈ s, (automorphicMultiplicity D C (S i) π : ℂ) * sTrace i =
        ∑ i, (automorphicMultiplicity D C (S i) π : ℂ) * sTrace i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      inactive_zero (S i) (hS i).2 (sTrace i) (hsTrace i) (mt (hs i).mpr hi)
  have restrictT :
      ∑ j ∈ t, (automorphicMultiplicity D C (T j) π : ℂ) * tTrace j =
        ∑ j, (automorphicMultiplicity D C (T j) π : ℂ) * tTrace j :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
      inactive_zero (T j) (hT j).2 (tTrace j) (htTrace j) (mt (ht j).mpr hj)
  have hmatchS : ∀ i ∈ s, ∃ j, (S i).IsInfinitesimallyEquivalent (T j) :=
    fun i hi => hST i ((hs i).mp hi).1 ((hs i).mp hi).2
  choose b hb using hmatchS
  rw [← restrictS, ← restrictT]
  refine Finset.sum_bij b (fun i hi => (ht _).mpr ((active_iff i _ (hb i hi)).mp
    ((hs i).mp hi))) ?_ ?_ ?_
  · intro i hi k hk heq
    by_contra hne
    have hmatch := hb k hk
    rw [← heq] at hmatch
    exact hsepS hne ((hb i hi).trans hmatch.symm)
  · intro j hj
    obtain ⟨i, hm⟩ := hTS j ((ht j).mp hj).1 ((ht j).mp hj).2
    have hi := (hs i).mpr ((active_iff i j hm).mpr ((ht j).mp hj))
    refine ⟨i, hi, ?_⟩
    by_contra hne
    exact hsepT hne ((hb i hi).symm.trans hm)
  · intro i hi
    have hm := hb i hi
    have htrace := (eqv i _ hm).hasTrace_iff μ f (sTrace i)
    rw [hm.automorphicMultiplicity_eq (π := π),
      RealRepresentation.hasTrace_unique (htrace.mp (hsTrace i)) (htTrace (b i hi))]

end Langlands.Shimura.KottwitzReal
