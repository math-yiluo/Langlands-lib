import Langlands.Representation.RealReductive.CartanLeviRoots
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.DiscreteSeriesCayleyWall

/-! # The common Cartan tangent and the roots of the norm-one Levi -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h c : LieSubalgebra ℝ R.lieAlgebra}

private theorem rootSpace_lie_complex {γ : c →ₗ[ℝ] ℂ}
    {Y : R.complexLieAlgebra} (hY : Y ∈ R.cartanRootSpace c γ) (X : R.complexCartanSubalgebra c) :
    ⁅(X : R.complexLieAlgebra), Y⁆ = R.complexCartanForm γ X • Y := by
  let L : R.complexCartanSubalgebra c →ₗ[ℂ] R.complexLieAlgebra := {
    toFun Z := ⁅(Z : R.complexLieAlgebra), Y⁆
    map_add' _ _ := add_lie _ _ _
    map_smul' a Z := smul_lie (R := ℂ) a (Z : R.complexLieAlgebra) Y }
  have he : L = (R.complexCartanForm γ).smulRight Y := by
    apply R.complexCartan_ext
    intro Z
    rw [LinearMap.smulRight_apply, R.complexCartanForm_one]
    exact (R.mem_cartanRootSpace c).mp hY Z
  exact LinearMap.congr_fun he X

/-- Root transport along a complex Lie automorphism mapping one Cartan to another. -/
theorem isCartanRoot_cartanFormPullback
    (e : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra)
    (f : R.complexCartanSubalgebra h ≃ₗ⁅ℂ⁆ R.complexCartanSubalgebra c)
    (he : ∀ X : R.complexCartanSubalgebra h, e X = (f X : R.complexLieAlgebra))
    {γ : c →ₗ[ℝ] ℂ} (hγ : R.IsCartanRoot c γ) : R.IsCartanRoot h (R.cartanFormPullback f γ) := by
  refine ⟨?_, ?_⟩
  · intro hzero
    apply hγ.1
    ext X
    obtain ⟨Y,hY⟩ := f.surjective (R.complexCartanOne X)
    change f Y = R.complexCartanOne X at hY
    have hp := LinearMap.congr_fun (R.complexCartanForm_pullback f γ) Y
    change R.complexCartanForm (R.cartanFormPullback f γ) Y = R.complexCartanForm γ (f Y) at hp
    rw [hY, R.complexCartanForm_one, hzero] at hp
    rw [← hp]
    exact (LinearMap.congr_fun (map_zero R.complexCartanLinearExtension) Y)
  obtain ⟨Y,hY,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ.2
  refine (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨e.symm Y, (R.mem_cartanRootSpace _).mpr ?_,
    fun hy => hne (e.symm.injective (hy.trans (map_zero _).symm))⟩
  intro X
  apply e.injective
  change e ⁅(R.complexCartanOne X : R.complexLieAlgebra), e.symm Y⁆ = _
  rw [LieEquiv.map_lie, he, map_smul, e.apply_symm_apply, rootSpace_lie_complex hY]
  exact congrArg (R.cartanFormPullback f γ X • ·) (e.apply_symm_apply Y).symm

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "Z" => rankOneRootKernel α
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "F" => P.inverseCayleyComplexEquiv (And.left hh)
local notation "E" => R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "ι" => Q.zeroLeviCartanInclusion zeroLeviLieAlgebra hh hQ
local notation "p" => Q.zeroLeviCartanProjection zeroLeviLieAlgebra hh hQ

/-- The compact Cartan of the norm-one Levi, in common tangent coordinates. -/
def wallLeviCartanEquiv : B ≃ₗ[ℝ] Z := by
  have hmem (X : B) : ι X ∈ Z := by
    obtain ⟨Y,hY,he⟩ := (Q.mem_zeroLeviCartan_iff zeroLeviLieAlgebra hh hQ _).mp X.property
    have hXY : ι X = Y := Subtype.ext (Subtype.ext
      ((Q.coe_zeroLeviLieInclusion zeroLeviLieAlgebra X).trans he))
    rw [hXY]
    exact cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hα.1 Y hY
  refine LinearEquiv.ofBijective ((ι).codRestrict Z hmem) ⟨?_, ?_⟩
  · intro X Y he
    have he' : ι X = ι Y := congrArg Subtype.val he
    simpa only [Q.zeroLeviCartanProjection_inclusion] using congrArg (p) he'
  · intro z
    obtain ⟨X,hX⟩ := Q.exists_zeroLeviCartanInclusion_eq zeroLeviLieAlgebra hh hQ z.val
      (ht.2 (T z).property)
    exact ⟨X, Subtype.ext hX⟩

theorem wallLeviCartanEquiv_apply (X : B) :
    (P.wallLeviCartanEquiv hh hα ht Q hQ X).val = ι X := rfl

theorem splitWallParameter_tangent (γ : k →ₗ[ℝ] ℂ) (z : Z) :
    P.splitWallParameter hh γ z.val = γ (T z) := by
  have he : F (R.complexCartanOne z.val) = R.complexCartanOne (T z) :=
    Subtype.ext (P.inverseCayleyComplexEquiv_one_tmul_of_root_zero hh.1 z.val z.property)
  change R.complexCartanForm γ (F (R.complexCartanOne z.val)) = _
  rw [he, R.complexCartanForm_one]

theorem splitWallParameter_coroot (γ : k →ₗ[ℝ] ℂ) :
    P.splitWallParameter hh γ P.coroot = -Complex.I * γ N := by
  have he : F (R.complexCartanOne P.coroot) = (-Complex.I) • R.complexCartanOne N := by
    apply Subtype.ext
    refine (P.inverseCayleyComplexEquiv_coroot hh.1).trans ?_
    change (-Complex.I) ⊗ₜ[ℝ] P.compactDirection =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] P.compactDirection)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change R.complexCartanForm γ (F (R.complexCartanOne P.coroot)) = _
  rw [he, map_smul, R.complexCartanForm_one, smul_eq_mul]

theorem isCartanRoot_splitWallParameter {γ : k →ₗ[ℝ] ℂ} (hγ : R.IsRoot k γ) :
    R.IsCartanRoot h (P.splitWallParameter hh γ) :=
  isCartanRoot_cartanFormPullback E F (fun _ => rfl) hγ

theorem isRoot_inverseCayleyForm {γ : h →ₗ[ℝ] ℂ} (hγ : R.IsCartanRoot h γ) :
    R.IsRoot k (P.inverseCayleyForm hh.1 γ) := by
  apply isCartanRoot_cartanFormPullback (E).symm (F).symm _ hγ
  intro X
  apply (E).injective
  refine ((E).apply_symm_apply (X : R.complexLieAlgebra)).trans ?_
  exact congrArg Subtype.val ((F).apply_symm_apply X).symm

theorem splitWallParameter_inverseCayleyForm (γ : h →ₗ[ℝ] ℂ) :
    P.splitWallParameter hh (P.inverseCayleyForm hh.1 γ) = γ := by
  ext X
  rw [← R.complexCartanForm_one, ← R.complexCartanForm_one γ,
    splitWallParameter, R.complexCartanForm_pullback, LinearMap.comp_apply,
    inverseCayleyForm, R.complexCartanForm_pullback, LinearMap.comp_apply]
  exact congrArg (R.complexCartanForm γ) ((F).symm_apply_apply _)

include ht in
theorem isImaginaryCartanRoot_splitWallParameter_iff {γ : k →ₗ[ℝ] ℂ} (hγ : R.IsRoot k γ) :
    R.IsImaginaryCartanRoot h (P.splitWallParameter hh γ) ↔ γ N = 0 := by
  have hr := P.isCartanRoot_splitWallParameter hh hγ
  constructor
  · intro hi
    have hz : P.splitWallParameter hh γ P.coroot = 0 :=
      Complex.ext (hi.2 _) (cartanRoot_im_eq_zero_of_mem_pSpace hh hr _
        (R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)))
    rw [P.splitWallParameter_coroot] at hz
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro hz
    refine ⟨hr, fun X => ?_⟩
    obtain ⟨⟨z,t⟩,rfl⟩ := P.splitWallChart.surjective X
    change (P.splitWallParameter hh γ (z.val + t • P.coroot)).re = 0
    rw [map_add, map_smul, P.splitWallParameter_coroot, hz, mul_zero, smul_zero, add_zero]
    exact cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hr _ (ht.2 (T z).property)

/-- Transfer a compact parameter to the norm-one Levi by the common tangent. -/
def wallLeviForm : (k →ₗ[ℝ] ℂ) →ₗ[ℂ] (B →ₗ[ℝ] ℂ) where
  toFun γ := (P.splitWallParameter hh γ).comp ι
  map_add' γ δ := by rw [map_add, LinearMap.add_comp]
  map_smul' a γ := by rw [map_smul]; rfl

local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ

theorem wallLeviForm_apply (γ : k →ₗ[ℝ] ℂ) (X : B) :
    L γ X = γ (T (A X)) := P.splitWallParameter_tangent hh γ (A X)

theorem wallLeviForm_apply_symm (γ : k →ₗ[ℝ] ℂ) (z : Z) :
    L γ ((A).symm z) = γ (T z) := by
  rw [P.wallLeviForm_apply hh hα ht, LinearEquiv.apply_symm_apply]

include ht hα in
theorem wallLeviForm_injOn :
    Set.InjOn (L) {γ : k →ₗ[ℝ] ℂ | γ N = 0} := by
  intro γ hγ δ hδ he
  change γ N = 0 at hγ
  change δ N = 0 at hδ
  ext X
  obtain ⟨⟨z,t⟩,rfl⟩ := (P.compactWallChart hh).surjective X
  change γ (T z + t • N) = δ (T z + t • N)
  rw [map_add, map_add, map_smul, map_smul, hγ, hδ, ← P.wallLeviForm_apply_symm hh hα ht Q hQ,
    he, P.wallLeviForm_apply_symm]

include ht hα in
/-- The compact roots trivial on the normal are precisely the Levi roots, without repetition. -/
theorem wallLeviForm_bijOn :
    Set.BijOn (L) {γ : k →ₗ[ℝ] ℂ | R.IsRoot k γ ∧ γ N = 0}
      {δ : B →ₗ[ℝ] ℂ | Q.zeroLevi.IsRoot B δ} := by
  refine ⟨?_, (P.wallLeviForm_injOn hh hα ht Q hQ).mono (fun _ hx => hx.2), ?_⟩
  · intro γ hγ
    exact Q.isCartanRoot_restriction zeroLeviLieAlgebra hh hQ
      ((P.isImaginaryCartanRoot_splitWallParameter_iff hh ht hγ.1).mpr hγ.2)
  · intro δ hδ
    have hi := Q.isImaginaryCartanRoot_extension zeroLeviLieAlgebra hh hQ hδ
    have hr := P.isRoot_inverseCayleyForm hh hi.1
    refine ⟨P.inverseCayleyForm hh.1 (δ.comp p), ⟨hr, ?_⟩, ?_⟩
    · rw [← P.isImaginaryCartanRoot_splitWallParameter_iff hh ht hr,
        P.splitWallParameter_inverseCayleyForm]
      exact hi
    · change (P.splitWallParameter hh _).comp ι = δ
      rw [P.splitWallParameter_inverseCayleyForm]
      ext X
      simp

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
