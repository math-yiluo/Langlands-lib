import Langlands.Ngo.Support.CupChern
import Langlands.Ngo.Support.CupScalar
import Langlands.GroupScheme.FiniteOrbitMap
import Langlands.AlgebraicGeometry.Picard.PicardLineBundleClasses
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Top exterior coefficient of a Chern power under an action -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The power of the first Chern class of a line bundle in the total cup ring. -/
noncomputable def cupChernPower (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (t : CupTwistIso ℓ X) (L : LineBundle X.left) (d : ℕ) : cupRing ℓ X :=
  ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) 2 (cupChern ℓ X t L.schemePic) ^ d

/-- Given an exterior presentation and nonvanishing on the group for ample
bundles, finite stabilizers force a unit top coefficient on the scheme acted on. -/
def OrbitCupStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
    (X Z : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
    ∀ (a : SchemeAction G X),
      (∀ x : point K ⟶ X, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ (d : ℕ), (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ G.X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ G.X) = cupScalar ℓ G.X →
    ∀ e : ExteriorAlgebra (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ≃ₐ[PadicAlgCl ℓ] cupRing ℓ G.X,
      (∀ v, e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) = compactIncl ℓ G.X 1 v) →
    ∀ (I : Type v) [LinearOrder I] [Fintype I] (b : Module.Basis I (PadicAlgCl ℓ) (compactGroup ℓ G.X 1)),
      Fintype.card I = 2 * d →
      let c := fun i : Finset I => cupPullback ℓ p (e (b.ExteriorAlgebra i))
      let expand := fun f : Finset I → cupRing ℓ X => ∑ i, c i * cupPullback ℓ q (f i)
      Function.Bijective expand ∧
        ∀ (t : CupTwistIso ℓ X) (L : LineBundle X.left), L.IsAmple →
        ∀ f, cupPullback ℓ (a.act p q) (cupChernPower ℓ X t L d) = expand f →
          IsUnit (f Finset.univ)

end Langlands.Ngo.Support
