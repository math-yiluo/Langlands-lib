import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# `⁰G` is of inner type and has trivial split component

For a linear real reductive group `R` of inner type and `R₀ = R.zeroReductive hR`, the real
reductive group `⁰G`, this module proves `zeroReductive_isInnerType` (`R₀` is of inner type) and
`zeroReductive_splitComponent` (`R₀.splitComponent = ⊥`).

## Inner type

Let `i : ⁰𝔤_ℂ → 𝔤_ℂ` be the complexification of the inclusion `⁰𝔤 → 𝔤`. It respects brackets
and is injective. Since `𝔤 = ⁰𝔤 + 𝔞_G` with `𝔞_G` central, every `X ∈ 𝔤_ℂ` is `i X₀` plus a
central element, so `ad X = ad (i X₀)`, and `exp (ad X) ∘ i = i ∘ exp (ad X₀)`
(`expAd_comp_of_lie`, computed with matrices). Hence every element `u` of `Ad(𝔤_ℂ)` satisfies
`u ∘ i = i ∘ w` for some `w ∈ Ad(⁰𝔤_ℂ)` (`exists_innerAutomorphism_intertwines`). For `m ∈ ⁰G`,
`Ad(m)` on `𝔤_ℂ` lies in `Ad(𝔤_ℂ)` by inner type of `R` and restricts along `i` to `Ad(m)` on
`⁰𝔤_ℂ`; injectivity of `i` gives `Ad(m) = w ∈ Ad(⁰𝔤_ℂ)`.

## Split component

`R₀` being of inner type, parts (o) and (ii) of `SplitComponentProductStatement` for `R₀` say
that `Y ∈ 𝔞_{⁰G}` with `exp Y ∈ R₀.zeroGroup` is `0`; and `R₀.zeroGroup` is all of `⁰G`
(`zeroGroup_zeroReductive`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

/-! ## Exponentials of adjoint maps along a bracket-preserving map -/

section ExpAd

variable {L₀ L : Type*} [LieRing L₀] [LieAlgebra ℂ L₀] [FiniteDimensional ℂ L₀]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open scoped Matrix.Norms.Operator Nat in
/-- **`exp (ad (i X)) ∘ i = i ∘ exp (ad X)`** for a linear map `i` that respects brackets:
`ad (i X) ∘ i = i ∘ ad X`, so the matrices satisfy `D P = P E`, hence `Dⁿ P = P Eⁿ` and
`exp D · P = P · exp E` (`toMatrix_expAd`). -/
theorem expAd_comp_of_lie (i : L₀ →ₗ[ℂ] L) (hi : ∀ X Y, i ⁅X, Y⁆ = ⁅i X, i Y⁆) (X : L₀) :
    (expAd L (i X)).comp i = i.comp (expAd L₀ X) := by
  let c := Module.finBasis ℂ L₀
  let b := Module.finBasis ℂ L
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ L (i X))
  let E := LinearMap.toMatrix c c (LieAlgebra.ad ℂ L₀ X)
  let P := LinearMap.toMatrix c b i
  have hcomp : (LieAlgebra.ad ℂ L (i X)).comp i = i.comp (LieAlgebra.ad ℂ L₀ X) := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    exact (hi X Z).symm
  have hm : D * P = P * E := by
    rw [← LinearMap.toMatrix_comp c b b, ← LinearMap.toMatrix_comp c c b, hcomp]
  have hp (n : ℕ) : D ^ n * P = P * E ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        D ^ (n + 1) * P = D * (D ^ n * P) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (D * P) * E ^ n := by rw [ih, Matrix.mul_assoc]
        _ = P * E ^ (n + 1) := by rw [hm, Matrix.mul_assoc, pow_succ']
  have he : NormedSpace.exp D * P = P * NormedSpace.exp E := by
    let left := mulRightLinearMap (Fin (Module.finrank ℂ L)) ℂ P
    let right := mulLeftLinearMap (Fin (Module.finrank ℂ L₀)) ℂ P
    have hl := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D).map
      left.toAddMonoidHom left.continuous_of_finiteDimensional
    have hr := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) E).map
      right.toAddMonoidHom right.continuous_of_finiteDimensional
    change HasSum (fun n : ℕ => ((n !⁻¹ : ℂ) • D ^ n) * P) (NormedSpace.exp D * P) at hl
    change HasSum (fun n : ℕ => P * ((n !⁻¹ : ℂ) • E ^ n)) (P * NormedSpace.exp E) at hr
    simp only [Matrix.smul_mul, hp] at hl
    simp only [Matrix.mul_smul] at hr
    exact hl.unique hr
  apply (LinearMap.toMatrix c b).injective
  rw [LinearMap.toMatrix_comp c b b, LinearMap.toMatrix_comp c c b, toMatrix_expAd, toMatrix_expAd]
  exact he

/-- **Inner automorphisms along a bracket-preserving map**: if `i : L₀ → L` respects brackets
and every element of `L` is `i X₀` plus a central element, then every `u ∈ Ad(L)` satisfies
`u ∘ i = i ∘ w` for some `w ∈ Ad(L₀)`. -/
theorem exists_innerAutomorphism_intertwines (i : L₀ →ₗ[ℂ] L)
    (hi : ∀ X Y, i ⁅X, Y⁆ = ⁅i X, i Y⁆)
    (hdec : ∀ X : L, ∃ X₀ : L₀, X - i X₀ ∈ LieAlgebra.center ℂ L)
    {u : (Module.End ℂ L)ˣ} (hu : u ∈ innerAutomorphismGroup L) :
    ∃ w ∈ innerAutomorphismGroup L₀,
      ∀ X : L₀, (u : Module.End ℂ L) (i X) = i ((w : Module.End ℂ L₀) X) := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨X, hX⟩ := hu
    obtain ⟨X₀, hX₀⟩ := hdec X
    obtain ⟨w, hw, hwval⟩ := exists_mem_innerAutomorphismGroup_val_eq_expAd L₀ X₀
    refine ⟨w, hw, fun Y => ?_⟩
    have had : LieAlgebra.ad ℂ L X = LieAlgebra.ad ℂ L (i X₀) := by
      apply LinearMap.ext
      intro Z
      have hz := (LieModule.mem_maxTrivSubmodule ℂ L L _).mp hX₀ Z
      rw [lie_sub, sub_eq_zero] at hz
      rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew X Z, ← lie_skew (i X₀) Z, hz]
    have hexp : expAd L X = expAd L (i X₀) := by
      unfold expAd
      rw [had]
    rw [hX, hwval, hexp]
    exact LinearMap.congr_fun (expAd_comp_of_lie i hi X₀) Y
  | one =>
    exact ⟨1, Subgroup.one_mem _, fun X => rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨w, hw, hwu⟩ := hu
    obtain ⟨w', hw', hwv⟩ := hv
    refine ⟨w * w', Subgroup.mul_mem _ hw hw', fun X => ?_⟩
    change (u : Module.End ℂ L) ((v : Module.End ℂ L) (i X)) =
      i ((w : Module.End ℂ L₀) ((w' : Module.End ℂ L₀) X))
    rw [hwv, hwu]
  | inv u _ hu =>
    obtain ⟨w, hw, hwu⟩ := hu
    refine ⟨w⁻¹, Subgroup.inv_mem _ hw, fun X => ?_⟩
    have h := hwu ((↑w⁻¹ : Module.End ℂ L₀) X)
    have hww : (w : Module.End ℂ L₀) ((↑w⁻¹ : Module.End ℂ L₀) X) = X := by
      rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    rw [hww] at h
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

end ExpAd

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)

/-- The complexification `⁰𝔤_ℂ → 𝔤_ℂ` of the inclusion `⁰𝔤 → 𝔤`. -/
def complexZeroLieInclusion :
    (R.zeroReductive hR).complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra :=
  LinearMap.baseChange ℂ (R.zeroLieInclusion hR).toLinearMap

@[simp] theorem complexZeroLieInclusion_tmul (a : ℂ) (Y : (R.zeroReductive hR).lieAlgebra) :
    R.complexZeroLieInclusion hR (a ⊗ₜ Y) = a ⊗ₜ R.zeroLieInclusion hR Y :=
  rfl

theorem complexZeroLieInclusion_lie (X Y : (R.zeroReductive hR).complexLieAlgebra) :
    R.complexZeroLieInclusion hR ⁅X, Y⁆ =
      ⁅R.complexZeroLieInclusion hR X, R.complexZeroLieInclusion hR Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, complexZeroLieInclusion_tmul,
        complexZeroLieInclusion_tmul, complexZeroLieInclusion_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, LieHom.map_lie]
    | add Y Z hY hZ => rw [LieRing.lie_add, map_add, hY, hZ, map_add, LieRing.lie_add]
  | add X Z hX hZ => rw [LieRing.add_lie, map_add, hX, hZ, map_add, LieRing.add_lie]

theorem complexZeroLieInclusion_injective :
    Function.Injective (R.complexZeroLieInclusion hR) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (R.zeroLieInclusion hR).toLinearMap (R.zeroLieInclusion_injective hR)
  unfold complexZeroLieInclusion
  rw [LinearMap.baseChange_eq_lTensor]
  exact h

/-- Every element of `𝔤_ℂ` is the image of an element of `⁰𝔤_ℂ` plus a central element:
`a ⊗ Y = a ⊗ ι(Y₀) + a ⊗ Z` with `Z ∈ 𝔞_G` central. -/
theorem exists_sub_complexZeroLieInclusion_mem_center (X : R.complexLieAlgebra) :
    ∃ X₀ : (R.zeroReductive hR).complexLieAlgebra,
      X - R.complexZeroLieInclusion hR X₀ ∈ LieAlgebra.center ℂ R.complexLieAlgebra := by
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    refine ⟨a ⊗ₜ R.lieZeroProjection hR Y, ?_⟩
    have hY := R.zeroLieInclusion_lieZeroProjection_add hR Y
    rw [complexZeroLieInclusion_tmul, ← TensorProduct.tmul_sub]
    have hsub : Y - R.zeroLieInclusion hR (R.lieZeroProjection hR Y) =
        (R.lieSplitProjection Y : R.lieAlgebra) := by
      rw [sub_eq_iff_eq_add', hY]
    rw [hsub]
    apply (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mpr
    intro W
    induction W using TensorProduct.inductionOn with
    | tmul b W =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      have hc := (R.lieSplitProjection Y).property.2
      rw [(LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hc W, TensorProduct.tmul_zero]
    | add W W' hW hW' => rw [LieRing.add_lie, hW, hW', add_zero]
  | add X X' hX hX' =>
    obtain ⟨X₀, hX₀⟩ := hX
    obtain ⟨X₀', hX₀'⟩ := hX'
    refine ⟨X₀ + X₀', ?_⟩
    rw [map_add, show X + X' - (R.complexZeroLieInclusion hR X₀ +
        R.complexZeroLieInclusion hR X₀') = (X - R.complexZeroLieInclusion hR X₀) +
        (X' - R.complexZeroLieInclusion hR X₀') by abel]
    exact (LieAlgebra.center ℂ R.complexLieAlgebra).add_mem hX₀ hX₀'

/-- `Ad(m)` on `𝔤_ℂ` restricts along `⁰𝔤_ℂ → 𝔤_ℂ` to `Ad(m)` on `⁰𝔤_ℂ`, for `m ∈ ⁰G`. -/
theorem complexAdjoint_complexZeroLieInclusion (m : R.zeroGroup)
    (X : (R.zeroReductive hR).complexLieAlgebra) :
    R.complexAdjoint (m : G) (R.complexZeroLieInclusion hR X) =
      R.complexZeroLieInclusion hR ((R.zeroReductive hR).complexAdjoint m X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    rw [complexZeroLieInclusion_tmul, complexAdjoint_tmul, complexAdjoint_tmul,
      complexZeroLieInclusion_tmul]
    rfl
  | add X X' hX hX' => rw [map_add, map_add, hX, hX', map_add, map_add]

/-- **`⁰G` is of inner type.** -/
theorem zeroReductive_isInnerType : (R.zeroReductive hR).IsInnerType := by
  intro m
  obtain ⟨w, hw, hwi⟩ := exists_innerAutomorphism_intertwines (R.complexZeroLieInclusion hR)
    (R.complexZeroLieInclusion_lie hR) (R.exists_sub_complexZeroLieInclusion_mem_center hR)
    (hR (m : G))
  convert hw using 1
  apply Units.ext
  apply LinearMap.ext
  intro X
  apply R.complexZeroLieInclusion_injective hR
  rw [← hwi X]
  exact (R.complexAdjoint_complexZeroLieInclusion hR m X).symm

/-- **The split component of `⁰G` is trivial.** -/
theorem zeroReductive_splitComponent : (R.zeroReductive hR).splitComponent = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨Y, hY, rfl⟩
  have hmem : (R.zeroReductive hR).exp Y ∈ (R.zeroReductive hR).zeroGroup := by
    rw [R.zeroGroup_zeroReductive hR]
    exact Subgroup.mem_top _
  rw [(R.zeroReductive hR).eq_zero_of_mem_lieSplitComponent_of_exp_mem
    (R.zeroReductive_isInnerType hR) hY hmem, exp_zero]
  exact Subgroup.one_mem _

end RealReductiveGroup

end Langlands.RealReductive
