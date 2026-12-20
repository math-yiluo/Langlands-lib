import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.Ngo.RegularOrbit
import Langlands.Algebra.Category.CommAlgCatExtendScalars

/-! # The open regular subfunctor of an affine Springer fibre -/

universe u v
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands

/-- On affine tests, base change to each point of `F` is the open where
some element of `s` is invertible locally. -/
def IsOpenImmersionOnAffines {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v}
    (α : F' ⟶ F) : Prop :=
  (∀ A, Function.Injective (α.app A)) ∧
  ∀ (A : CommAlgCat.{u} k) (x : F.obj A), ∃ s : Set A,
    ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range (α.app B) ↔ Ideal.span (f.hom '' s) = ⊤

namespace GroupScheme.Loop

/-- Openness for stable regular loci and for smooth section orbits after
restriction from a finite residue extension. -/
def SpringerOpenStatement : Prop :=
  (∀ {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    (D : SpringerDatum G) [IsSeparated D.V.hom],
    γ[G.X, D.V].left ⁻¹ᵁ D.regular = (snd G.X D.V).left ⁻¹ᵁ D.regular →
      IsOpenImmersionOnAffines D.regularInclusion) ∧
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S} [IsSeparated V.hom]
    (b : SchemeAction G V) (ε : C ⟶ V) (U : V.left.Opens) (_ : Ngo.SmoothSectionOrbit b ε U)
    (r : Spec (CommRingCat.of (PowerSeries K)) ⟶ S) (a : Over.mk r ⟶ C),
    IsOpenImmersionOnAffines (Functor.whiskerLeft (CommAlgCat.extendScalars (CommRingCat.of k) K)
      (SpringerDatum.specialize (k := CommRingCat.of K) b r (a ≫ ε) U).regularInclusion)

end GroupScheme.Loop
end Langlands
