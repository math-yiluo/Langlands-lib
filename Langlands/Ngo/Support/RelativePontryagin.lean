import Langlands.Ngo.Support.RelativeCap
import WeilConjectures.SmoothPurity.TateTwistPullback

/-! # Cap with the regular action on relative homology -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 900000

/-- Extend a cap map to coefficients in a complex on the base, transporting
the second factor and the output by the same comparison. -/
def capWithCoefficients {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D E : C} (t : B ⊗ D ≅ E) (c : A ⊗ B ⟶ B) : A ⊗ E ⟶ E :=
  A ◁ t.inv ≫ (α_ A B D).inv ≫ c ▷ D ≫ t.hom

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S G Z : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- Pull the Tate source through the compact direct image by the exceptional
projection formula and the pullback isomorphism of Tate twists. -/
def relativeTwistIso (g : G ⟶ S) (d : ℕ) :
    relativeCompact ℓ g ⊗ boundedConstructibleTateTwist ℓ S d (2 * d) ≅ relativeHomology ℓ g d :=
  let B := boundedConstructibleTateTwist ℓ S d (2 * d)
  let t := boundedConstructibleUpperStarTateTwistIso ℓ g d (2 * d)
  let v := asIso (boundedConstructibleExceptionalProjectionMorphism ℓ g (𝟙_ _) B)
  v ≪≫ (boundedConstructibleLowerShriek ℓ g).mapIso ((λ_ _) ≪≫ t)

/-- Cap with the multiplication map, twisting the second copy and the output. -/
def IsRelativePontryagin {g : G ⟶ S} {p q m : Z ⟶ G} (sq : IsPullback p q g g)
    (w : q ≫ g = m ≫ g) (d : ℕ)
    (mulMap : relativeHomology ℓ g d ⊗ relativeHomology ℓ g d ⟶ relativeHomology ℓ g d) : Prop :=
  ∃ c, IsRelativeCap ℓ sq w d c ∧ mulMap = capWithCoefficients (relativeTwistIso ℓ g d) c

/-- The product defined by the regular action has the trace presentation in
multiplication coordinates and is a split epimorphism. -/
def RelativePontryaginStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (H : GroupScheme S.left) (W : Over S.left),
    let F := Over.map S.hom
    ∀ [LocallyOfFiniteType (F.obj H.X).hom] [QuasiCompact (F.obj H.X).hom] [IsSeparated (F.obj H.X).hom]
      [LocallyOfFiniteType (F.obj W).hom] [QuasiCompact (F.obj W).hom] [IsSeparated (F.obj W).hom]
      (p q : W ⟶ H.X) (d : ℕ) [SmoothOfRelativeDimension d H.X.hom],
      let g := relativeStructure S H.X
      let m := F.map (p * q)
      let A := relativeHomology ℓ g d
      ∀ sq : IsPullback (F.map p) (F.map q) g g,
        ∃ sm : IsPullback (F.map p) m g g,
          (∃! mulMap, IsRelativePontryagin ℓ sq (sq.w.symm.trans sm.w) d mulMap) ∧
          ∀ mulMap, IsRelativePontryagin ℓ sq (sq.w.symm.trans sm.w) d mulMap →
            (∃ e : A ⊗ A ≅ A ⊗ A, mulMap = e.hom ≫ smoothTrace ℓ g d ▷ A ≫ (λ_ A).hom) ∧
            ∃ σ : A ⟶ A ⊗ A, σ ≫ mulMap = 𝟙 A

end Langlands.Ngo.Support
