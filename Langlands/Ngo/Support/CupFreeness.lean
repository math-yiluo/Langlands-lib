import Langlands.Ngo.Support.OrbitCup
import Langlands.Ngo.Support.CupGrading

/-! # Free exterior action by singleton coefficients on a proper scheme -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u v w

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- Under ample Chern power nonvanishing on the group, the singleton
coefficients for a proper action with finite stabilizers give a free exterior
module on total cup cohomology, lowering cohomological degree. -/
def CupFreenessStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] [ConnectedSpace G.X.left]
    (d : ℕ), topologicalKrullDim G.X.left ≤ (d : WithBot ℕ∞) →
    (∃ M : LineBundle G.X.left, M.IsAmple) →
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (a : SchemeAction G X),
      (∀ x : point K ⟶ X, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ (_t : CupTwistIso ℓ X) (L : LineBundle X.left), L.IsAmple →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ G.X)] [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ G.X) = cupScalar ℓ G.X →
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X →
      Module.Finite (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ∧
      Module.finrank (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) = 2 * d ∧
      ∃ e : ExteriorAlgebra (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ≃ₐ[PadicAlgCl ℓ] cupRing ℓ G.X,
        (∀ v, e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) = compactIncl ℓ G.X 1 v) ∧
        ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
          [IsSeparated Z.hom] (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
        ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ Z)],
          algebraMap (PadicAlgCl ℓ) (cupRing ℓ Z) = cupScalar ℓ Z →
        ∀ (I : Type v) [LinearOrder I] [Fintype I] (b : Module.Basis I (PadicAlgCl ℓ) (compactGroup ℓ G.X 1)),
          ∃ κ : cupRing ℓ Z ≃ₗ[PadicAlgCl ℓ] (Finset I → cupRing ℓ X),
            (∀ z, z = ∑ s, cupPullback ℓ p (e (b.ExteriorAlgebra s)) * cupPullback ℓ q (κ z s)) ∧
            ∀ (W : Type w) [AddCommGroup W] [Module (PadicAlgCl ℓ) W] (b' : Module.Basis I (PadicAlgCl ℓ) W),
              let E := ExteriorAlgebra (PadicAlgCl ℓ) W
              let A := fun (i : I) (x : cupRing ℓ X) => κ (cupPullback ℓ (a.act p q) x) {i}
              (∃ _m : Module E (cupRing ℓ X), IsScalarTower (PadicAlgCl ℓ) E (cupRing ℓ X) ∧
                ∀ i x, ExteriorAlgebra.ι (PadicAlgCl ℓ) (b' i) • x = A i x) ∧
              ∀ [Module E (cupRing ℓ X)] [IsScalarTower (PadicAlgCl ℓ) E (cupRing ℓ X)],
                (∀ i x, ExteriorAlgebra.ι (PadicAlgCl ℓ) (b' i) • x = A i x) →
                Module.Free E (cupRing ℓ X) ∧
                  ∀ H, IsCupGrading ℓ X H → ∀ n x, x ∈ H n → ∀ s : Finset I,
                    b'.ExteriorAlgebra s • x ∈ H (n - s.card)

end Langlands.Ngo.Support
