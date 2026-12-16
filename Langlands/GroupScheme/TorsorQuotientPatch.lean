import Langlands.GroupScheme.TorsorPatchSection
import Langlands.GroupScheme.TorsorQuotient

/-! # Patching torsors equipped with equivariant maps -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Patching data comprising two torsors, their overlap isomorphism, and
equivariant maps which match under that isomorphism. -/
structure SectionPatch where
  A : Patch G i j
  s : A.Section Z

namespace SectionPatch

variable {G Z i j} (B C : SectionPatch G Z i j)

/-- A morphism preserves the sections on both pieces. -/
@[ext] structure Hom where
  e : B.A ⟶ C.A
  comm : C.s.precomp e = B.s

variable {B C}

def Hom.symm (v : Hom B C) : Hom C B where
  e := Groupoid.inv v.e
  comm := by
    rw [← v.comm, ← Patch.Section.precomp_comp, Groupoid.inv_comp,
      Patch.Section.precomp_id]

instance : Groupoid (SectionPatch G Z i j) where
  Hom := Hom
  id B := ⟨𝟙 B.A, B.s.precomp_id⟩
  comp v w := ⟨v.e ≫ w.e, by rw [Patch.Section.precomp_comp, w.comm, v.comm]⟩
  inv v := v.symm
  id_comp v := Hom.ext (Category.id_comp v.e)
  comp_id v := Hom.ext (Category.comp_id v.e)
  assoc v w t := Hom.ext (Category.assoc v.e w.e t.e)
  inv_comp v := Hom.ext (Groupoid.inv_comp v.e)
  comp_inv v := Hom.ext (Groupoid.comp_inv v.e)

variable (G Z i j)

/-- Forget the sections on the two pieces. -/
def forget : SectionPatch G Z i j ⥤ Patch G i j where
  obj B := B.A
  map v := v.e

instance : (forget G Z i j).Faithful where
  map_injective h := Hom.ext h

end SectionPatch

namespace QuotientObject

lemma precomp_eq {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
    {A B : QuotientObject G Z} (v : A ⟶ B) : B.a.precomp v.e = A.a :=
  EquivariantMap.ext v.comm

/-- Restriction of the torsor together with its equivariant map. -/
def restrictPatch : QuotientObject G Z ⥤ SectionPatch G Z i j where
  obj B := ⟨(FppfTorsor.restrictPatch G i j).obj B.P, B.a.restrictPatch i j⟩
  map {B C} v := ⟨(FppfTorsor.restrictPatch G i j).map v.e, by
    change (C.a.restrictPatch i j).precomp _ = B.a.restrictPatch i j
    rw [← EquivariantMap.restrictPatch_precomp, precomp_eq v]⟩
  map_id B := SectionPatch.Hom.ext ((FppfTorsor.restrictPatch G i j).map_id B.P)
  map_comp v w := SectionPatch.Hom.ext ((FppfTorsor.restrictPatch G i j).map_comp v.e w.e)

/-- If torsors glue and the matching sections on each restricted global torsor
come uniquely from global sections, restriction of pairs is an equivalence. -/
theorem restrictPatch_isEquivalence
    (h : (FppfTorsor.restrictPatch G i j).IsEquivalence)
    (hs : ∀ P : FppfTorsor G,
      Function.Bijective (fun a : P.EquivariantMap Z => a.restrictPatch i j)) :
    (restrictPatch G Z i j).IsEquivalence where
  faithful := by
    constructor
    intro B C v w hv
    exact Hom.ext ((FppfTorsor.restrictPatch G i j).map_injective
      (congrArg SectionPatch.Hom.e hv))
  full := by
    constructor
    intro B C v
    obtain ⟨f, hf⟩ := (FppfTorsor.restrictPatch G i j).map_surjective
      (X := B.P) (Y := C.P) v.e
    have he : C.a.precomp f = B.a := by
      apply (hs B.P).injective
      change (C.a.precomp f).restrictPatch i j = B.a.restrictPatch i j
      rw [EquivariantMap.restrictPatch_precomp, hf]
      exact v.comm
    exact ⟨⟨f, congrArg EquivariantMap.hom he⟩, SectionPatch.Hom.ext hf⟩
  essSurj := by
    constructor
    intro B
    obtain ⟨P, ⟨e⟩⟩ := h.essSurj.mem_essImage B.A
    obtain ⟨a, ha⟩ := (hs P).surjective (B.s.precomp e.hom)
    let C : QuotientObject G Z := ⟨P, a⟩
    let v : (restrictPatch G Z i j).obj C ⟶ B := ⟨e.hom, ha.symm⟩
    exact ⟨C, ⟨(Groupoid.isoEquivHom _ _).symm v⟩⟩

/-- The two Cartier gluing assertions give the equivalence for the quotient groupoid. -/
theorem restrictPatch_cartier (ht : CartierPatchingStatement.{u})
    (hs : CartierSectionStatement.{u}) [Flat G.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [IsAffineHom Z.hom]
    {I : S.IdealSheafData} (hI : IsCartierPatch I i j) :
    (restrictPatch G Z i j).IsEquivalence :=
  restrictPatch_isEquivalence G Z i j (ht G I i j hI) (fun P => hs G P Z I i j hI)

end QuotientObject

end Langlands.GroupScheme.FppfTorsor
