import Langlands.AbelianScheme.Tate.SemiabelianModelFrobenius
import Langlands.AbelianScheme.Tate.PrimeAdicExactness
import Langlands.AbelianVariety.FiniteField.FrobeniusTateWeilPowers
import Langlands.LinearAlgebra.ScalarKernelSemisimplicity

/-! # Weights of a common Frobenius power on a semiabelian model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Tate.PrimeAdic Langlands.Cohomology.Weights
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme

/-- The toric image is exactly the eigenspace of the field size. The remaining
spectrum has weight one and the full action is semisimple. -/
def HasSemiabelianWeights {V D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
    (q : ℕ) (T : Module.End ℂ V) (i : D →ₗ[ℂ] V) : Prop :=
  T.IsSemisimple ∧ T.eigenspace (q : ℂ) = LinearMap.range i ∧ ¬ T.HasEigenvalue 1 ∧
    ∀ z, T.HasEigenvalue z → z ≠ (q : ℂ) → Cohomology.Weights.IsWeilNumber q 1 z

private theorem weight_one_ne {q : ℕ} (hq : 1 < q) {z : ℂ} (hz : Cohomology.Weights.IsWeilNumber q 1 z) :
    z ≠ (q : ℂ) ∧ z ≠ 1 := by
  have h : ‖z‖ ^ 2 = (q : ℝ) := by
    rw [show ‖z‖ = radius q 1 from hz.2 z (minpoly.aeval ℚ z), radius,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    norm_num
  have hr : 1 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rintro rfl
    rw [Complex.norm_natCast] at h
    nlinarith
  · rintro rfl
    rw [norm_one, one_pow] at h
    linarith

private theorem weights_of_exact {V W D : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup D] [Module ℂ D]
    {q : ℕ} (hq : 1 < q) {T : Module.End ℂ V} {U : Module.End ℂ W}
    {i : D →ₗ[ℂ] V} {p : V →ₗ[ℂ] W} (he : Function.Exact i p)
    (hp : LinearAlgebra.HasScalarKernel T U p (q : ℂ)) (hs : U.IsSemisimple)
    (hw : ∀ z, U.HasEigenvalue z → Cohomology.Weights.IsWeilNumber q 1 z) : HasSemiabelianWeights q T i := by
  have hn : ¬ U.HasEigenvalue (q : ℂ) := fun h => (weight_one_ne hq (hw _ h)).1 rfl
  refine ⟨hp.isSemisimple hs hn, (hp.eigenspace_eq_ker hn).trans he.linearMap_ker_eq, ?_, ?_⟩
  · intro h
    have hne : (1 : ℂ) ≠ q := by exact_mod_cast hq.ne
    exact (weight_one_ne hq (hw _ ((hp.eigenvalue_or h).resolve_left hne))).2 rfl
  · exact fun z hz hnz => hw _ ((hp.eigenvalue_or hz).resolve_left hnz)

namespace SplitSemiabelianPresentation

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]
  {J : CommGroupScheme (Spec (.of k))} (P : SplitSemiabelianPresentation J)
  {H : Grp (Over (Spec (.of F)))} (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H)
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "o" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "T" => modelTateAction j ℓ (CategoryTheory.End.asHom (arithmeticFrobeniusTest F k))
local notation "ι" => rationalMap o ℓ (toricHom P)
local notation "π" => rationalMap o ℓ (CommGroupScheme.groupHom (quotientMap P))

theorem rationalTate_exact : Function.Exact ι π := by
  let q := CommGroupScheme.groupHom P.quotientMap
  let i := CommGroupScheme.groupHom P.torusIso.hom
  let r := CommGroupScheme.groupHom P.torusIso.inv
  have hri : r ≫ i = 𝟙 _ := congrArg CommGroupScheme.groupHom P.torusIso.inv_hom_id
  have := padic_flat ℓ
  have he : Function.Exact (rationalMap o ℓ (GroupScheme.kernelι q)) π :=
    Module.Flat.lTensor_exact ℚ_[ℓ] (map_kernelι_exact ℓ o q)
  change Function.Exact (rationalMap o ℓ (i ≫ GroupScheme.kernelι q)) π
  rw [rationalMap_comp]
  intro x
  rw [he x]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨rationalMap o ℓ r y, ?_⟩
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (rationalMap o ℓ i),
      ← rationalMap_comp, hri, rationalMap_id, LinearMap.id_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨rationalMap o ℓ i y, rfl⟩

theorem exists_hasSemiabelianWeights [Algebra ℚ_[ℓ] ℂ] (hℓ : (ℓ : k) ≠ 0)
    (h : P.HasModelFrobeniusPower j ℓ) :
    ∃ n : ℕ, 0 < n ∧ HasSemiabelianWeights (Nat.card F ^ n) ((T ^ n).baseChange ℂ) ((ι).baseChange ℂ) := by
  obtain ⟨M, hM, A, w, n, r, hn, hr, hq, ht, ha⟩ := h
  have hMℓ : (ℓ : M) ≠ 0 := fun h0 => hℓ (by simpa using congrArg (algebraMap M k) h0)
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have := rationalTateAtClosure_finite hg hMℓ
  let p := w.toLinearMap.comp π
  have he : Function.Exact ι p := by
    intro x
    change w (π x) = 0 ↔ _
    rw [map_eq_zero_iff w w.injective, P.rationalTate_exact ℓ x]
  have hp : LinearAlgebra.HasScalarKernel (T ^ n) (rationalTateFrobenius A ℓ ^ r) p
      ((Nat.card F ^ n : ℕ) : ℚ_[ℓ]) := by
    refine ⟨LinearMap.ext fun x => (ha x).symm, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := (he x).mp hx
    rw [ht, Nat.cast_smul_eq_nsmul]
  have hp' := hp.baseChange ℂ
  rw [map_natCast] at hp'
  have hf : 1 < Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨hs, hw⟩ := rationalTateFrobenius_pow_isSemisimple_and_hasWeilEigenvalues A ℓ hMℓ hr
  refine ⟨n, hn, weights_of_exact (p := p.baseChange ℂ) (one_lt_pow₀ hf hn.ne') (Module.Flat.lTensor_exact ℂ he) hp' hs ?_⟩
  rw [hq]
  exact hw

end SplitSemiabelianPresentation
end Langlands.AbelianScheme
