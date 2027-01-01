import Langlands.CategoryTheory.CounitDescent
import Langlands.Representation.Aubert.Connected.Rank

/-! # Prescribed lifts from induction on connected support strata -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v uB vB uZ vZ

namespace Langlands.Aubert.General.RationalPointFamily.Connected

open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CategoryTheory.AdjunctionLift

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

/-- The data on each rank are the prescribed isomorphism on induction and a
faithful right adjoint to induction there. For contravariant functors use the
opposite target category. -/
def RankDescentStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν),
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let C := (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory
    let A := fun t => Rank.{u,v} hG i ν hi hν t
    let j := fun t => rationalRankInclusion.{u,v} hG i ν hi hν t
    ∀ {B : ℕ → Type uB} [∀ t, Category.{vB} (B t)]
      (I : ∀ t, B t ⥤ A t) (R : ∀ t, A t ⥤ B t) (_ : ∀ t, I t ⊣ R t)
      [∀ t, (R t).Faithful] {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
      (F E : C ⥤ Z) [F.Additive] [E.Additive] [PreservesFiniteColimits F]
      [PreservesFiniteColimits E] (cmp : ∀ t, I t ⋙ j t ⋙ F ≅ I t ⋙ j t ⋙ E),
      (∀ t, NaturalOnImage (i := I t) (cmp t)) ↔
        ∃! iso : F ≅ E, ∀ t, Functor.isoWhiskerLeft (I t) (Functor.isoWhiskerLeft (j t) iso) = cmp t

end Langlands.Aubert.General.RationalPointFamily.Connected
