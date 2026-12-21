import Langlands.Endoscopy.MW.Parabolic

/-! # Geometric nonemptiness and inner twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A geometric point of the twisted space inducing the identity on the group. -/
def GeometricallyInner (θ : G ≅ G) : Prop :=
  ∃ z : Over.mk (toAlgebraicClosure F) ⟶ G.X,
    ∀ (U : Over (Spec (CommRingCat.of F))) (a : U ⟶ Over.mk (toAlgebraicClosure F))
      (x : U ⟶ G.X), (a ≫ z) * (x ≫ θ.hom.hom.hom) * (a ≫ z)⁻¹ = x

/-- After extending scalars to the algebraic closure, the action of `p` is
conjugation by a point of `D`. The point is chosen on a test over both `T`
and the closure and must work on all its further pullbacks. -/
def ActsThrough (θ : G ≅ G) (D : SubgroupFunctor G)
    {T : Over (Spec (CommRingCat.of F))} (p : T ⟶ G.X) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (a : U ⟶ T) (_ : U ⟶ Over.mk (toAlgebraicClosure F)),
    ∃ m ∈ D.carrier U, ∀ (V : Over (Spec (CommRingCat.of F))) (b : V ⟶ U) (x : V ⟶ G.X),
      (b ≫ a ≫ p) * (x ≫ θ.hom.hom.hom) * (b ≫ a ≫ p)⁻¹ =
        (b ≫ m) * x * (b ≫ m)⁻¹

/-- A geometric parabolic point suffices for a rational origin of the pair.
In the inner case the Levi space is intrinsic to the ordinary Levi. -/
def ParabolicDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (A : ParabolicPair G) (θ : G ≅ G),
    ((A.parabolicPoints θ (Over.mk (toAlgebraicClosure F))).Nonempty ↔
      Nonempty (A.Origin θ)) ∧
    (GeometricallyInner θ →
      Nonempty (A.Origin θ) ∧
      (∀ (T : Over (Spec (CommRingCat.of F))) (p : T ⟶ G.X),
        p ∈ A.leviPoints θ T ↔ ActsThrough θ (SubgroupFunctor.range A.m) p) ∧
      ∀ B : ParabolicPair G, SubgroupFunctor.range A.m = SubgroupFunctor.range B.m →
        A.leviPoints θ = B.leviPoints θ)

end Langlands.Endoscopy.MW
