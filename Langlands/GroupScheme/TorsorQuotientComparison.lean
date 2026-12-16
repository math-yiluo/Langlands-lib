import Langlands.GroupScheme.TorsorQuotient
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.PresheafTorsor.Quotient
import Langlands.AlgebraicGeometry.AlgebraicSpace.FppfQuotientRepresentability

/-! # Comparison with the quotient groupoid of fppf sheaf torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {G : GroupScheme S}

theorem points_locallyNonempty (P : FppfTorsor G) (T : Over S) :
    PresheafTorsor.sectionSieve P.points T ∈ (Scheme.fppfTopology.over S) T := by
  let U := Over.mk (Limits.pullback.snd P.X.hom T.hom ≫ T.hom)
  let p : U ⟶ T := Over.homMk (Limits.pullback.snd _ _) rfl
  let x : U ⟶ P.X := Over.homMk (Limits.pullback.fst _ _) Limits.pullback.condition
  have : Flat p.left := inferInstanceAs (Flat (Limits.pullback.snd P.X.hom T.hom))
  have : LocallyOfFinitePresentation p.left :=
    inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd P.X.hom T.hom))
  have : Surjective p.left := inferInstanceAs (Surjective (Limits.pullback.snd P.X.hom T.hom))
  apply (fppfTopology S).superset_covering ?_ (generate_singleton_mem_fppfTopology p)
  rw [Sieve.generate_le_iff, Presieve.singleton_le_iff]
  exact ⟨⟨x⟩⟩

/-- The fppf sheaf torsor of points of a scheme torsor. -/
def sheafTorsor (P : FppfTorsor G) : PresheafTorsor.Fppf G where
  F := P.points
  isSheaf := P.isSheaf_points
  action := P.pointsAction
  locallyNonempty := P.points_locallyNonempty

namespace QuotientObject

variable (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]

/-- Passage to points on quotient fibres. -/
def toSheaf : QuotientObject G Z ⥤ PresheafTorsor.QuotientObject G Z where
  obj A := ⟨A.P.sheafTorsor, (schemeYoneda S).map A.a.hom,
    fun g x => A.a.equivariant g x.down⟩
  map v := ⟨(schemeYoneda S).mapIso v.e.iso, fun g x => congrArg ULift.up (v.e.equivariant g x.down),
    by
      change (schemeYoneda S).map v.e.iso.hom ≫ (schemeYoneda S).map _ = (schemeYoneda S).map _
      rw [← Functor.map_comp, v.comm]⟩
  map_id A := PresheafTorsor.QuotientObject.Hom.ext ((schemeYoneda S).mapIso_refl _)
  map_comp v w := PresheafTorsor.QuotientObject.Hom.ext ((schemeYoneda S).mapIso_trans _ _)

instance : (toSheaf G Z).Faithful where
  map_injective {A B} f g h := by
    apply Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply (schemeYoneda S).map_injective
    exact congrArg (fun v => v.e.hom) h

instance : (toSheaf G Z).Full where
  map_surjective {A B} v := by
    let a : PresheafTorsor.ActionMap A.P.pointsAction B.P.pointsAction :=
      ⟨v.e.hom, v.equivariant⟩
    obtain ⟨f, hf⟩ := (pointsMapEquiv A.P B.P).surjective a
    have he : (schemeYoneda S).map f.iso.hom = v.e.hom :=
      congrArg PresheafTorsor.ActionMap.hom hf
    have hc : f.iso.hom ≫ B.a.hom = A.a.hom := by
      apply (schemeYoneda S).map_injective
      rw [Functor.map_comp, he]
      exact v.comm
    exact ⟨⟨f, hc⟩, PresheafTorsor.QuotientObject.Hom.ext (Iso.ext he)⟩

/-- A sheaf torsor with an equivariant map is in the essential image precisely
when its underlying presheaf has a representation with fppf structure morphism. -/
theorem essImage_toSheaf_iff (A : PresheafTorsor.QuotientObject G Z) :
    (toSheaf G Z).essImage A ↔ ∃ X : Over S, Flat X.hom ∧ LocallyOfFinitePresentation X.hom ∧
      Surjective X.hom ∧ Nonempty (A.P.F.RepresentableBy X) := by
  constructor
  · rintro ⟨B, ⟨e⟩⟩
    exact ⟨B.P.X, B.P.flat, B.P.lfp, B.P.surjective, ⟨B.P.representsPoints.ofIso e.hom.e⟩⟩
  · rintro ⟨X, hflat, hlfp, hsurj, ⟨E⟩⟩
    let P := A.P.action.realize E
    let e : P.points ≅ A.P.F := Functor.RepresentableBy.equivUliftYonedaIso.{u+1} A.P.F X E
    obtain ⟨f, hf⟩ := (schemeYoneda S).map_surjective (e.hom ≫ A.a)
    have he {T : Over S} (g : T ⟶ G.X) (x : T ⟶ P.X) :
        e.hom.app (op T) ⟨g • x⟩ = A.P.action.act g (e.hom.app (op T) ⟨x⟩) :=
      A.P.action.realize_smul E g x
    have ha {T : Over S} (x : T ⟶ P.X) :
        x ≫ f = (A.a.app (op T) (e.hom.app (op T) ⟨x⟩)).down :=
      congrArg (fun a => (a.app (op T) ⟨x⟩).down) hf
    let B : QuotientObject G Z := ⟨P, f, by
      intro T g x
      rw [ha, he, A.equivariant, ha]⟩
    let v : (toSheaf G Z).obj B ⟶ A := ⟨e, fun g x => he g x.down, hf.symm⟩
    exact ⟨B, ⟨(Groupoid.isoEquivHom _ _).symm v⟩⟩

end QuotientObject
end Langlands.GroupScheme.FppfTorsor
