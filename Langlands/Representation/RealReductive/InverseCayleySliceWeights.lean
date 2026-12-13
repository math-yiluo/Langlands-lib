import Langlands.Algebra.HarishChandra.RootReflectionGroupCongr
import Langlands.Representation.RealReductive.InverseCayleyFacet

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)

open private parameterCharacter_natural from Langlands.Representation.RealReductive.InnerCartanTransport
namespace RealCartanRootTriple
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α) (h : R.IsCartanSubalgebra 𝔱)
local notation "C" => P.inverseCayleyCartan h
local notation "K" => R.cartanSliceSubalgebra C
local notation "eK" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra C) e𝔤
local notation "E" => R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
local notation "T" => P.inverseCayleyComplexEquiv h

/-- Transport a form to the adjacent Cartan by inverse Cayley transform. -/
def inverseCayleyForm : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℂ] (C →ₗ[ℝ] ℂ) := R.cartanFormPullback (T).symm

theorem inverseCayleyForm_apply (Λ₀ : 𝔱 →ₗ[ℝ] ℂ) (X : R.complexCartanSubalgebra 𝔱) :
    R.complexCartanForm (P.inverseCayleyForm h Λ₀) (T X) = R.complexCartanForm Λ₀ X := by
  refine (LinearMap.congr_fun (R.complexCartanForm_pullback (T).symm Λ₀) (T X)).trans ?_
  change R.complexCartanForm Λ₀ ((T).symm (T X)) = _
  exact congrArg (R.complexCartanForm Λ₀) ((T).symm_apply_apply X)

theorem inverseCayleyForm_character (Λ₀ : 𝔱 →ₗ[ℝ] ℂ) :
    R.cartanSliceParameterCharacter (P.isCartanSubalgebra_inverseCayleyCartan h)
        (R.cartanSliceForm C (P.inverseCayleyForm h Λ₀)) =
      R.cartanSliceParameterCharacter h (R.cartanSliceForm 𝔱 Λ₀) := by
  rw [R.cartanSliceParameterCharacter_eq_complex, R.cartanSliceParameterCharacter_eq_complex]
  apply AlgHom.ext
  intro z
  have he := parameterCharacter_natural E (P.inverseCayleyCartan_complexification h).symm
    (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h)
    (R.isSplitCartan_complexified splitCartanOfReductive C (P.isCartanSubalgebra_inverseCayleyCartan h))
    _ _ (P.inverseCayleyForm_apply h Λ₀) z
  let χ := highestWeightParameterCharacter (R.isSplitCartan_complexified splitCartanOfReductive C
    (P.isCartanSubalgebra_inverseCayleyCartan h)) (R.complexCartanForm (P.inverseCayleyForm h Λ₀))
  exact (congrArg χ (R.complexExpAdjoint_enveloping_apply_center ((Real.pi / 2 : ℂ) • P.rotationGenerator) z)).symm.trans he

theorem inverseCayleyForm_coroots {𝔟 : LieSubalgebra ℝ R.lieAlgebra}
    {τ : (𝔟 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)}
    (hp : R.IsCompactCorootTransport fun Λ₀ => R.complexCartanForm (τ Λ₀)) :
    R.IsCompactCorootTransport fun Λ₀ => R.complexCartanForm (((P.inverseCayleyForm h).comp τ) Λ₀) := by
  refine hp.pullback (E).symm (T).symm.toLinearEquiv ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := (T).surjective y
    change (E).symm (E (x : R.complexLieAlgebra)) = ((T).symm (T x) : R.complexLieAlgebra)
    rw [LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
  · intro ν y
    exact LinearMap.congr_fun (R.complexCartanForm_pullback (T).symm (τ ν)) y

local notation "E₁" => LieEquiv.trans (LieEquiv.symm e𝔤) (LieEquiv.trans E e𝔤)
local notation "T₁" => LieEquiv.toLinearEquiv (LieEquiv.trans (LieEquiv.symm eH) (LieEquiv.trans T eK))

/-- Match Weyl indices on both sides in exponential chart coordinates. -/
def inverseCayleyWeyl : W ≃* rootReflectionGroup K :=
  rootReflectionGroupCongr E₁ T₁ (fun _ => rfl)

set_option maxHeartbeats 850000 in
theorem inverseCayleyWeyl_apply (Λ₀ : 𝔱 →ₗ[ℝ] ℂ) (w : W) (X : R.complexCartanSubalgebra 𝔱) :
    (P.inverseCayleyWeyl h w).val (R.cartanSliceForm C (P.inverseCayleyForm h Λ₀)) (eK (T X)) =
      w.val (R.cartanSliceForm 𝔱 Λ₀) (eH X) := by
  have he (y : H) : R.cartanSliceForm C (P.inverseCayleyForm h Λ₀) (T₁ y) =
      R.cartanSliceForm 𝔱 Λ₀ y := by
    obtain ⟨x, rfl⟩ := (eH).surjective y
    change R.cartanSliceForm C _ (eK (T ((eH).symm (eH x)))) = _
    rw [LieEquiv.symm_apply_apply]
    exact (R.cartanSliceForm_apply_transport C _ (T x)).trans
      ((P.inverseCayleyForm_apply h Λ₀ x).trans (R.cartanSliceForm_apply_transport 𝔱 Λ₀ x).symm)
  have he' : T₁ (eH X) = eK (T X) := by
    change eK (T ((eH).symm (eH X))) = _
    rw [LieEquiv.symm_apply_apply]
  exact (congrArg ((P.inverseCayleyWeyl h w).val (R.cartanSliceForm C (P.inverseCayleyForm h Λ₀))) he').symm.trans
    (rootReflectionGroupCongr_apply E₁ T₁ (fun _ => rfl) w he (eH X))

local notation "V" => rankOneRootKernel α

/-- The common root kernel in the adjacent Cartan. -/
def inverseCayleyTangent : V →ₗ[ℝ] C where
  toFun z := ⟨z.val, (P.mem_inverseCayleyCartan h _).mpr ⟨z.val, z.property, 0, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The compact generator in the adjacent Cartan. -/
def inverseCayleyNormal : C :=
  ⟨P.compactDirection, (P.mem_inverseCayleyCartan h _).mpr ⟨0, by simp, 1, by simp⟩⟩

local notation "ν₀" => R.cartanSliceForm 𝔱
local notation "ν₁" => R.cartanSliceForm C
local notation "D" => P.inverseCayleyForm h
local notation "w₁" => P.inverseCayleyWeyl h
local notation "j" => P.inverseCayleyTangent h
local notation "n" => P.inverseCayleyNormal h

theorem inverseCayleyWeyl_tangent (Λ₀ : 𝔱 →ₗ[ℝ] ℂ) (w : W) (z : V) :
    R.cartanSliceRestrictForm C ((w₁ w).val (ν₁ (D Λ₀))) (j z) =
      R.sliceWallWeight α (w.val (ν₀ Λ₀)) z := by
  have he : T (R.complexCartanOne z.val) = R.complexCartanOne (j z) :=
    Subtype.ext (P.inverseCayleyComplexEquiv_one_tmul_of_root_zero h z.val z.property)
  exact (congrArg (fun y : R.complexCartanSubalgebra C => (w₁ w).val (ν₁ (D Λ₀)) (eK y)) he).symm.trans
    (P.inverseCayleyWeyl_apply h Λ₀ w (R.complexCartanOne z.val))

theorem inverseCayleyWeyl_splitRate (ht : R.IsThetaStableCartan 𝔱) (Λ₀ : 𝔱 →ₗ[ℝ] ℂ)
    (w : W) (Y : ↥S) (hy : R.cartanSplitRoot 𝔱 α Y = 0) :
    R.sliceSplitRate ((P.inverseCayleyWeyl ht.1 w).val
      (R.cartanSliceForm _ (P.inverseCayleyForm ht.1 Λ₀))) (P.inverseCayleySplitVector ht Y hy) =
      R.sliceSplitRate (w.val (ν₀ Λ₀)) Y :=
  congrArg Complex.re (P.inverseCayleyWeyl_tangent ht.1 Λ₀ w ⟨R.splitCartanInclusion 𝔱 Y, hy⟩)

private theorem imaginary_eval {U : Type*} [AddCommGroup U] [Module ℂ U]
    (f : U →ₗ[ℂ] ℂ) (x : U) (v : ℂ) (h : f ((-Complex.I) • x) = v) : f x = Complex.I * v := by
  rw [← h, map_smul, smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

set_option maxHeartbeats 850000 in
theorem inverseCayleyWeyl_normal (Λ₀ : 𝔱 →ₗ[ℝ] ℂ) (w : W) :
    R.cartanSliceRestrictForm C ((w₁ w).val (ν₁ (D Λ₀))) n =
      Complex.I * w.val (ν₀ Λ₀) P.sliceCoroot := by
  have he : T (R.complexCartanOne P.coroot) = (-Complex.I) • R.complexCartanOne n := by
    apply Subtype.ext
    refine (P.inverseCayleyComplexEquiv_coroot h).trans ?_
    change (-Complex.I) ⊗ₜ[ℝ] P.compactDirection =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] P.compactDirection)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have he' := (congrArg (fun y : R.complexCartanSubalgebra C => (w₁ w).val (ν₁ (D Λ₀)) (eK y)) he).symm.trans
    (P.inverseCayleyWeyl_apply h Λ₀ w (R.complexCartanOne P.coroot))
  let F : R.complexCartanSubalgebra C →ₗ[ℂ] ℂ := ((w₁ w).val (ν₁ (D Λ₀))).comp (eK).toLinearEquiv.toLinearMap
  change F ((-Complex.I) • R.complexCartanOne n) = w.val (ν₀ Λ₀) P.sliceCoroot at he'
  exact imaginary_eval F (R.complexCartanOne n) _ he'

theorem sliceCoroot_eq_twice (ha : R.IsRealCartanRoot 𝔱 α) {ν : H →ₗ[ℂ] ℂ}
    (hr : IsRealCorootRegular ν) :
    ν P.sliceCoroot = 2 * (R.sliceSplitRate ν P.splitNormal : ℂ) := by
  obtain ⟨r, _, he⟩ := hr _ _ (P.normalized_sliceCoroot ha)
  rw [P.sliceSplitRate_normal, he, Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem sliceWall_split_apply (ha : R.IsRealCartanRoot 𝔱 α) {ν : H →ₗ[ℂ] ℂ}
    (hr : IsRealCorootRegular ν) (z : V) (t : ℝ) :
    R.cartanSliceRestrictForm 𝔱 ν (z.val + t • P.coroot) =
      R.sliceWallWeight α ν z + 2 * (R.sliceSplitRate ν P.splitNormal * t : ℝ) := by
  rw [map_add, map_smul]
  change R.sliceWallWeight α ν z + t • ν P.sliceCoroot = _
  rw [P.sliceCoroot_eq_twice ha hr, Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem compact_eval {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] ℂ) (x y : U) (v u : ℂ) (r t : ℝ) (hx : f x = v) (hy : f y = Complex.I * u)
    (hu : u = 2 * r) : f (x + t • y) = v + 2 * Complex.I * (r * t : ℝ) := by
  rw [map_add, map_smul, hx, hy, hu, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem inverseCayleyWeyl_compact_apply (ha : R.IsRealCartanRoot 𝔱 α) {Λ₀ : 𝔱 →ₗ[ℝ] ℂ}
    (hr : IsRealCorootRegular (ν₀ Λ₀)) (w : W) (z : V) (t : ℝ) :
    R.cartanSliceRestrictForm C ((w₁ w).val (ν₁ (D Λ₀))) (j z + t • n) =
      R.sliceWallWeight α (w.val (ν₀ Λ₀)) z +
        2 * Complex.I * (R.sliceSplitRate (w.val (ν₀ Λ₀)) P.splitNormal * t : ℝ) := by
  exact compact_eval (R.cartanSliceRestrictForm C ((w₁ w).val (ν₁ (D Λ₀)))) (j z) n _ _ _ t
    (P.inverseCayleyWeyl_tangent h Λ₀ w z) (P.inverseCayleyWeyl_normal h Λ₀ w)
    (P.sliceCoroot_eq_twice ha (hr.weyl (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h) w))

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
