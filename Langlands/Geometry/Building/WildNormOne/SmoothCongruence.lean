import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # Congruence from two sections of a smooth test for a norm-one torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.WildNormOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 120000

/-- Two integral sections with the same reduction, evaluating a morphism
on the generic fibre at the identity and at `x`. -/
def HasSmoothTest (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    (x : rationalPoints G) : Prop :=
  let O := ↥(fixedFieldIntegers F)
  let K := ↥(inertiaFixedField F)
  letI : Algebra O K := inferInstanceAs (Algebra (fixedFieldIntegers F) (inertiaFixedField F))
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra O A) (_ : Algebra.Smooth O A)
    (p q : A →ₐ[O] O) (y : G.affinePoints (CommAlgCat.of K (K ⊗[O] A))),
    (∀ z : A, IsLocalRing.residue O (p z) = IsLocalRing.residue O (q z)) ∧
    G.affinePointMap (CommAlgCat.ofHom (AlgHom.liftEquiv O K A K
      ((Algebra.ofId O K).comp p))) y = 1 ∧
    G.affinePointMap (CommAlgCat.ofHom (AlgHom.liftEquiv O K A K
      ((Algebra.ofId O K).comp q))) y = rationalCoeffEquiv K G x

/-- For the kernel of the norm from a finite Galois field extension,
a smooth test places the point in the intrinsic group of depth one. -/
def SmoothCongruenceStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let K := ↥(inertiaFixedField F)
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      [IsAffine (torus K D).X.left] (hT : IsTorus (torus K D).toGrp)
      (x : rationalPoints (torus K D).toGrp),
      HasSmoothTest F (torus K D).toGrp x → x ∈ minimalCongruentPoints F (torus K D) hT 1

end Langlands.Geometry.Building.WildNormOne
