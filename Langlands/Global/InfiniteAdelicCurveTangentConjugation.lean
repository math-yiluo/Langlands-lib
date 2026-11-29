import Langlands.Global.InfiniteAdelicLeviEnveloping
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Algebra.HarishChandra.ScalarShiftComplexification
import Langlands.Automorphic.GroupSchemeInfiniteTranslation

/-! # Conjugation of curve tangents and of enveloping maps at infinity

Tangent conjugation by `g ∈ G(F_∞)` carries the curve tangents of a subset `S` into those of
`g S g⁻¹`. For a rational point `w`, the point map of the inner automorphism `int(w)` is
conjugation by the image of `w` in `G(F_∞)`, so the tangent map and the enveloping map of
`j ≫ int(w)` are those of `j` followed by the adjoint action. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme Langlands.Geometry.Manifold Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The chain rule at a point given up to equality, for manifold targets. -/
theorem mfderiv_comp_apply_of_eq_manifold {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] [TopologicalSpace M''] [ChartedSpace E'' M'']
    {f : M → M'} {g : M' → M''} {x : M} {y : M'}
    (hg : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E'') g y) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
    (hy : f x = y) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) := by
  subst hy
  exact mfderiv_comp_apply _ hg hf v

variable (F : Type u) [Field F]

section Conjugation

variable [NumberField F]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- Tangent conjugation by `g` carries curve tangents of `S` to curve tangents of `g S g⁻¹`. -/
theorem groupTangentConjugation_mem_curveTangents (g : InfiniteAdelicGroupPoints F G)
    (S : Set (InfiniteAdelicGroupPoints F G))
    (X : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G))
    (hX : X ∈ curveTangents F hsmooth S) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    groupTangentConjugation 𝓘(ℝ, smoothModel F d) g X ∈
      curveTangents F hsmooth ((fun h => g * h * g⁻¹) '' S) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  obtain ⟨c, hc, hc0, hcS, rfl⟩ := hX
  have hconj := contMDiff_conjugation 𝓘(ℝ, smoothModel F d) g
  refine ⟨(fun h => g * h * g⁻¹) ∘ c, hconj.comp hc, ?_, fun t => ⟨c t, hcS t, rfl⟩, ?_⟩
  · change g * c 0 * g⁻¹ = 1
    rw [hc0, mul_one, mul_inv_cancel]
  · exact mfderiv_comp_apply_of_eq_manifold (hconj.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) hc0 _

/-- The complexified tangent conjugation carries the complex span of the curve tangents of `S`
into that of `g S g⁻¹`. -/
theorem extendLieHom_conjugation_map_span_le (g : InfiniteAdelicGroupPoints F G)
    (S : Set (InfiniteAdelicGroupPoints F G)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) '' curveTangents F hsmooth S)).map
        (Langlands.Algebra.ComplexLieExtension.extendLieHom
          (groupTangentConjugationLieEquiv 𝓘(ℝ, smoothModel F d) g).toLieHom).toLinearMap ≤
      Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) ''
        curveTangents F hsmooth ((fun h => g * h * g⁻¹) '' S)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨groupTangentConjugation 𝓘(ℝ, smoothModel F d) g X,
    groupTangentConjugation_mem_curveTangents F hsmooth g S X hX, ?_⟩
  rfl

end Conjugation

section Inner

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The image in `G(F_∞)` of a rational point. -/
def infinitePoint (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    InfiniteAdelicGroupPoints F G :=
  G.constantPoint w ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (InfiniteAdeleRing F))))

theorem infinitePoint_inv (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    infinitePoint F w⁻¹ = (infinitePoint F w)⁻¹ :=
  G.constantPoint_inv w _

/-- The point map of the inner automorphism `int(w)` is conjugation by the image of `w`. -/
theorem affinePointsTarget_innerIso_hom (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (x : InfiniteAdelicGroupPoints F G) :
    G.affinePointsTarget (G.innerIso w).hom (CommAlgCat.of F (InfiniteAdeleRing F)) x =
      infinitePoint F w * x * (infinitePoint F w)⁻¹ :=
  G.comp_innerIso_hom w _ x

theorem affinePointsTarget_innerIso_inv (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (x : InfiniteAdelicGroupPoints F G) :
    G.affinePointsTarget (G.innerIso w).inv (CommAlgCat.of F (InfiniteAdeleRing F)) x =
      (infinitePoint F w)⁻¹ * x * infinitePoint F w := by
  rw [← innerIso_inv_hom, affinePointsTarget_innerIso_hom, infinitePoint_inv, inv_inv]

end Inner


section Transport

variable [NumberField F] {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
  [IsAffine G.X.left] {e d : ℕ} (hsmoothH : SmoothOfRelativeDimension e H.X.hom)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

omit [NumberField F] [IsAffine H.X.left] [IsAffine G.X.left] in
/-- The point map of a composite is the composite of the point maps. -/
theorem affinePointsTarget_comp {K : GroupScheme (Spec (CommRingCat.of F))} (j : H ⟶ G)
    (k : G ⟶ K) (x : InfiniteAdelicGroupPoints F H) :
    H.affinePointsTarget (j ≫ k) (CommAlgCat.of F (InfiniteAdeleRing F)) x =
      G.affinePointsTarget k (CommAlgCat.of F (InfiniteAdeleRing F))
        (H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) x) := by
  rw [affinePointsTarget_apply, affinePointsTarget_apply, affinePointsTarget_apply]
  rfl

/-- Chain rule for tangent maps of morphisms of group schemes. -/
theorem pointTangent_comp {K : GroupScheme (Spec (CommRingCat.of F))} [IsAffine K.X.left] {f : ℕ}
    (hsmoothK : SmoothOfRelativeDimension f K.X.hom) (j : H ⟶ G) (k : G ⟶ K)
    (X : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F H hsmoothH
      GroupLieAlgebra 𝓘(ℝ, smoothModel F e) (InfiniteAdelicGroupPoints F H)) :
    pointTangent F hsmoothH hsmoothK (j ≫ k) X =
      pointTangent F hsmooth hsmoothK k (pointTangent F hsmoothH hsmooth j X) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothChartedSpace F K hsmoothK
  have hj := contMDiff_affinePointsTarget F hsmoothH hsmooth j
  have hk := contMDiff_affinePointsTarget F hsmooth hsmoothK k
  have h1 : H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) 1 = 1 := map_one _
  have hfun : (H.affinePointsTarget (j ≫ k) (CommAlgCat.of F (InfiniteAdeleRing F)) :
      InfiniteAdelicGroupPoints F H → InfiniteAdelicGroupPoints F K) =
      G.affinePointsTarget k (CommAlgCat.of F (InfiniteAdeleRing F)) ∘
        H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) := by
    funext x
    exact affinePointsTarget_comp F j k x
  change mfderiv 𝓘(ℝ, smoothModel F e) 𝓘(ℝ, smoothModel F f)
      (H.affinePointsTarget (j ≫ k) (CommAlgCat.of F (InfiniteAdeleRing F))) 1 X =
    mfderiv 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F f)
      (G.affinePointsTarget k (CommAlgCat.of F (InfiniteAdeleRing F))) 1
      (mfderiv 𝓘(ℝ, smoothModel F e) 𝓘(ℝ, smoothModel F d)
        (H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))) 1 X)
  rw [hfun]
  exact mfderiv_comp_apply_of_eq_manifold (hk.mdifferentiable (by simp) _)
    (hj.mdifferentiable (by simp) 1) h1 X

/-- The tangent map of `int(w)⁻¹` is tangent conjugation by the inverse of the image of `w`. -/
theorem pointTangent_innerIso_inv (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (X : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    pointTangent F hsmooth hsmooth (G.innerIso w).inv X =
      groupTangentConjugation 𝓘(ℝ, smoothModel F d) (infinitePoint F w)⁻¹ X := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  have hfun : (G.affinePointsTarget (G.innerIso w).inv (CommAlgCat.of F (InfiniteAdeleRing F)) :
      InfiniteAdelicGroupPoints F G → InfiniteAdelicGroupPoints F G) =
      fun h => (infinitePoint F w)⁻¹ * h * ((infinitePoint F w)⁻¹)⁻¹ := by
    funext x
    rw [inv_inv]
    exact affinePointsTarget_innerIso_inv F w x
  change mfderiv 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d)
      (G.affinePointsTarget (G.innerIso w).inv (CommAlgCat.of F (InfiniteAdeleRing F))) 1 X = _
  rw [hfun]
  rfl

/-- The tangent map of `j ≫ int(w)⁻¹` is the tangent map of `j` followed by tangent
conjugation by the inverse of the image of `w`. -/
theorem pointTangent_comp_innerIso_inv (j : H ⟶ G)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (X : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F H hsmoothH
      GroupLieAlgebra 𝓘(ℝ, smoothModel F e) (InfiniteAdelicGroupPoints F H)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    pointTangent F hsmoothH hsmooth (j ≫ (G.innerIso w).inv) X =
      groupTangentConjugation 𝓘(ℝ, smoothModel F d) (infinitePoint F w)⁻¹
        (pointTangent F hsmoothH hsmooth j X) := by
  rw [pointTangent_comp F hsmoothH hsmooth hsmooth j (G.innerIso w).inv X]
  exact pointTangent_innerIso_inv F hsmooth w _

/-- The adjoint automorphism by the inverse of the image of `w` turns the enveloping map of `j`
into that of `j ≫ int(w)⁻¹`. -/
theorem adelicEnvelopingConjugation_pointEnvelopingMap (j : H ⟶ G)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (y : AdelicEnvelopingAlgebra F H hsmoothH) :
    adelicEnvelopingConjugation F G hsmooth (infinitePoint F w)⁻¹
        (pointEnvelopingMap F hsmoothH hsmooth j y) =
      pointEnvelopingMap F hsmoothH hsmooth (j ≫ (G.innerIso w).inv) y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  have h : (adelicEnvelopingConjugation F G hsmooth (infinitePoint F w)⁻¹).comp
      (pointEnvelopingMap F hsmoothH hsmooth j) =
      pointEnvelopingMap F hsmoothH hsmooth (j ≫ (G.innerIso w).inv) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Z
    change adelicEnvelopingConjugation F G hsmooth (infinitePoint F w)⁻¹
        (pointEnvelopingMap F hsmoothH hsmooth j (UniversalEnvelopingAlgebra.ι ℂ Z)) =
      pointEnvelopingMap F hsmoothH hsmooth (j ≫ (G.innerIso w).inv)
        (UniversalEnvelopingAlgebra.ι ℂ Z)
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      rw [pointEnvelopingMap_ι_tmul, pointEnvelopingMap_ι_tmul,
        adelicEnvelopingConjugation_ι_tmul, pointTangent_comp_innerIso_inv]
      rfl
    | add Z₁ Z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact congrArg (fun φ : AdelicEnvelopingAlgebra F H hsmoothH →ₐ[ℂ]
    AdelicEnvelopingAlgebra F G hsmooth => φ y) h

end Transport

section Ideal

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- The curve right ideal of `S` is the generator right ideal of the complex span of the curve
tangents of `S`. -/
theorem curveRightIdeal_eq_generatorRightIdeal (S : Set (InfiniteAdelicGroupPoints F G)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    curveRightIdeal F hsmooth S = generatorRightIdeal
      (Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) '' curveTangents F hsmooth S)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  rw [generatorRightIdeal_span]
  unfold curveRightIdeal
  congr 1
  ext a
  constructor
  · rintro ⟨X, hX, b, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, b, rfl⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, b, rfl⟩
    exact ⟨X, hX, b, rfl⟩

theorem curveTangents_mono {S S' : Set (InfiniteAdelicGroupPoints F G)} (h : S ⊆ S') :
    curveTangents F hsmooth S ⊆ curveTangents F hsmooth S' := by
  rintro X ⟨c, hc, hc0, hcS, hX⟩
  exact ⟨c, hc, hc0, fun t => h (hcS t), hX⟩

/-- The curve right ideal is monotone in the subset. -/
theorem curveRightIdeal_mono {S S' : Set (InfiniteAdelicGroupPoints F G)} (h : S ⊆ S') :
    curveRightIdeal F hsmooth S ≤ curveRightIdeal F hsmooth S' := by
  apply Submodule.span_mono
  rintro a ⟨X, hX, b, rfl⟩
  exact ⟨X, curveTangents_mono F hsmooth h hX, b, rfl⟩

/-- The adjoint automorphism by `g` carries the curve right ideal of `S` into that of
`g S g⁻¹`. -/
theorem adelicEnvelopingConjugation_mem_curveRightIdeal (g : InfiniteAdelicGroupPoints F G)
    (S : Set (InfiniteAdelicGroupPoints F G)) {a : AdelicEnvelopingAlgebra F G hsmooth}
    (ha : a ∈ curveRightIdeal F hsmooth S) :
    adelicEnvelopingConjugation F G hsmooth g a ∈
      curveRightIdeal F hsmooth ((fun h => g * h * g⁻¹) '' S) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨X, hX, b, rfl⟩ := ha
    rw [map_mul, adelicEnvelopingConjugation_ι_tmul]
    exact Submodule.subset_span ⟨_, groupTangentConjugation_mem_curveTangents F hsmooth g S X hX,
      _, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

end Ideal

end Langlands.Global.InfiniteAdelicGroupPoints
