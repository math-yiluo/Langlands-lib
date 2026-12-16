import Langlands.GroupScheme.Lie.VectorMap
import Langlands.GroupScheme.Lie.VectorSchemeProof

/-! # Evaluating differentials and base scalars on affine Lie schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec R)} [IsAffineHom H.X.hom]

/-- The universal tangent vector represents the identity of the Lie scheme. -/
theorem vectorPoints_universalVector :
    vectorPoints G (functionAlgebra G) (universalVector G) = 𝟙 (vectorScheme G) := by
  rw [vectorPoints_apply, universalVector, Equiv.apply_symm_apply]
  exact (algSpec R).map_id _

/-- Morphisms out of the Lie scheme agree if they agree on all its affine points. -/
theorem vectorScheme_hom_ext {X : Over (Spec R)} {p q : vectorScheme G ⟶ X}
    (he : ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Additive (lieKernel G A)),
      vectorPoints G A x ≫ p = vectorPoints G A x ≫ q) : p = q := by
  refine (Category.id_comp p).symm.trans (Eq.trans ?_ (Category.id_comp q))
  rw [← vectorPoints_universalVector]
  exact he _ _

section Points

variable (A : Type u) [CommRing A] [Algebra R A] (x : Additive (lieKernel G A))

/-- Precomposition by a Lie point amounts to changing coefficients by its evaluation map. -/
theorem vectorPoints_comp_vectorPoints (y : Additive (lieKernel H (functionAlgebra G))) :
    vectorPoints G A x ≫ vectorPoints H (functionAlgebra G) y =
      vectorPoints H A (lieKernelMapLinear H (evaluation G A x) y) :=
  (vectorPoints_naturality H (evaluation G A x) y).symm

/-- Evaluating the universal vector at a point recovers that point. -/
theorem lieKernelMapLinear_universalVector :
    lieKernelMapLinear G (evaluation G A x) (universalVector G) = x := by
  apply (vectorPoints G A).injective
  rw [← vectorPoints_comp_vectorPoints, vectorPoints_universalVector, Category.comp_id]

/-- A scalar from the base acts on the tangent kernel through its image in the test algebra. -/
theorem vectorPoints_vectorScale (c : R) :
    vectorPoints G A x ≫ vectorScale G c = vectorPoints G A (algebraMap R A c • x) := by
  rw [vectorScale, vectorPoints_comp_vectorPoints, map_smulₛₗ,
    lieKernelMapLinear_universalVector]
  exact congrArg (fun b : A => vectorPoints G A (b • x)) ((evaluation G A x).commutes c)

end Points

variable {G}

/-- On affine points the Lie scheme map is the differential on dual-number kernels. -/
theorem vectorPoints_vectorMap (f : G ⟶ H) (A : Type u) [CommRing A] [Algebra R A]
    (x : Additive (lieKernel G A)) :
    vectorPoints G A x ≫ vectorMap f = vectorPoints H A (targetMapLinear f A x) := by
  rw [vectorMap, vectorPoints_comp_vectorPoints, ← lieKernelTargetLinear_map,
    lieKernelMapLinear_universalVector]

/-- Differentiation is functorial and commutes with base scalars on affine Lie schemes. -/
theorem vectorMap_spec : VectorMapStatement.{u} := by
  intro R G _
  refine ⟨?_, ?_, ?_, vectorPoints_vectorScale G, ?_⟩
  · apply vectorScheme_hom_ext G
    intro A _ _ x
    rw [vectorPoints_vectorMap, Category.comp_id]
    apply congrArg (vectorPoints G A)
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  · apply vectorScheme_hom_ext G
    intro A _ _ x
    rw [vectorPoints_vectorScale, map_one, one_smul, Category.comp_id]
  · intro a b
    apply vectorScheme_hom_ext G
    intro A _ _ x
    simp only [← Category.assoc, vectorPoints_vectorScale, map_mul, mul_smul]
  · intro H _ f
    refine ⟨vectorPoints_vectorMap f, ?_, ?_⟩
    · intro c
      apply vectorScheme_hom_ext G
      intro A _ _ x
      simp only [← Category.assoc, vectorPoints_vectorScale, vectorPoints_vectorMap, map_smul]
    · intro K _ g
      apply vectorScheme_hom_ext G
      intro A _ _ x
      simp only [← Category.assoc, vectorPoints_vectorMap]
      apply congrArg (vectorPoints K A)
      apply Additive.toMul.injective
      apply Subtype.ext
      exact (Category.assoc _ _ _).symm

end Langlands.GroupScheme.Lie
