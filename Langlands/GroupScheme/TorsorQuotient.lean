import Langlands.GroupScheme.FppfTorsor

/-! # The groupoid of scheme torsors with an equivariant map -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]

/-- An object of the quotient fibre described using scheme torsors and left actions. -/
structure QuotientObject where
  P : FppfTorsor G
  a : P.EquivariantMap Z

namespace QuotientObject

variable {G Z} (A B : QuotientObject G Z)

/-- An isomorphism of the underlying torsors over the target of the two maps. -/
@[ext] structure Hom where
  e : A.P ⟶ B.P
  comm : e.iso.hom ≫ B.a.hom = A.a.hom

variable {A B}

def Hom.symm (f : Hom A B) : Hom B A where
  e := f.e.symm
  comm := by
    change f.e.iso.inv ≫ A.a.hom = B.a.hom
    rw [← f.comm, Iso.inv_hom_id_assoc]

instance : Groupoid (QuotientObject G Z) where
  Hom := Hom
  id A := ⟨𝟙 A.P, Category.id_comp _⟩
  comp f g := ⟨f.e ≫ g.e, by
    change (f.e.iso.hom ≫ g.e.iso.hom) ≫ _ = _
    rw [Category.assoc, g.comm, f.comm]⟩
  inv f := f.symm
  id_comp f := Hom.ext (Category.id_comp f.e)
  comp_id f := Hom.ext (Category.comp_id f.e)
  assoc f g h := Hom.ext (Category.assoc f.e g.e h.e)
  inv_comp f := Hom.ext (Groupoid.inv_comp f.e)
  comp_inv f := Hom.ext (Groupoid.comp_inv f.e)

@[simp] lemma id_e (A : QuotientObject G Z) : Hom.e (𝟙 A) = 𝟙 A.P := rfl

@[simp] lemma comp_e {C : QuotientObject G Z} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).e = f.e ≫ g.e := rfl

@[reassoc] lemma Hom.comm_apply (f : A ⟶ B) {T : Over S} (p : T ⟶ A.P.X) :
    (p ≫ f.e.iso.hom) ≫ B.a.hom = p ≫ A.a.hom := by
  rw [Category.assoc, f.comm]

variable (G Z)

/-- Forget the map to the space being acted on. -/
def forget : QuotientObject G Z ⥤ FppfTorsor G where
  obj A := A.P
  map f := f.e

instance : (forget G Z).Faithful where
  map_injective h := Hom.ext h

variable {G Z} {Y : Over S} [ModObj G.X Y] (b : Z ⟶ Y) [IsModHom G.X b]

/-- Change the target by an equivariant morphism. -/
def postcompose : QuotientObject G Z ⥤ QuotientObject G Y where
  obj A := ⟨A.P, A.a.hom ≫ b, by
    intro T g p
    rw [← Category.assoc, A.a.equivariant, IsModHom.map_smul, Category.assoc]⟩
  map f := ⟨f.e, by
    change f.e.iso.hom ≫ _ ≫ b = _ ≫ b
    rw [← Category.assoc, f.comm]⟩

instance : (postcompose (G := G) b).Faithful where
  map_injective h := by
    have e := congrArg Hom.e h
    exact Hom.ext e

instance [Mono b] : (postcompose (G := G) b).Full where
  map_surjective {A B} f := by
    let e : A.P ⟶ B.P := f.e
    have he : e.iso.hom ≫ B.a.hom = A.a.hom := by
      apply (cancel_mono b).mp
      rw [Category.assoc]
      exact f.comm
    exact ⟨⟨e, he⟩, Hom.ext rfl⟩

end QuotientObject

namespace EquivariantMap

variable {G Z} {P : FppfTorsor G} (s : 𝟙_ (Over S) ⟶ P.X)

lemma comp_eq (a : P.EquivariantMap Z) {T : Over S} (x : T ⟶ P.X) :
    x ≫ a.hom = torsorDiff P.isIso_leftSMul (toUnit T ≫ s) x • (toUnit T ≫ s ≫ a.hom) := by
  rw [← Category.assoc, ← a.equivariant, torsorDiff_smul]

/-- A section of the torsor identifies its equivariant maps with points of the target. -/
def pointEquiv : P.EquivariantMap Z ≃ (𝟙_ (Over S) ⟶ Z) :=
  Equiv.ofBijective (fun a => s ≫ a.hom) (by
    constructor
    · intro a b e
      change s ≫ a.hom = s ≫ b.hom at e
      apply EquivariantMap.ext
      have h := (comp_eq s a (𝟙 P.X)).trans (by
        rw [e]
        exact (comp_eq s b (𝟙 P.X)).symm : _ = 𝟙 P.X ≫ b.hom)
      simpa only [Category.id_comp] using h
    · intro z
      let d := torsorDiff P.isIso_leftSMul (toUnit P.X ≫ s) (𝟙 P.X)
      have hd {T : Over S} (x : T ⟶ P.X) :
          (x ≫ d) • (toUnit T ≫ s) = x := by
        have h := congrArg (x ≫ ·) (torsorDiff_smul P.isIso_leftSMul (toUnit P.X ≫ s) (𝟙 P.X))
        rw [ModObj.comp_smul, comp_toUnit_assoc, Category.comp_id] at h
        exact h
      have hu {T : Over S} (g : T ⟶ G.X) (x : T ⟶ P.X) :
          (g • x) ≫ d = g * (x ≫ d) := by
        apply (P.simplyTransitive (toUnit T ≫ s) (g • x)).unique (hd _)
        rw [mul_smul, hd]
      have hs : s ≫ d = 1 := by
        apply (P.simplyTransitive (toUnit _ ≫ s) s).unique (hd _)
        rw [one_smul, toUnit_unit, Category.id_comp]
      refine ⟨⟨d • (toUnit P.X ≫ z), ?_⟩, ?_⟩
      · intro T g x
        rw [ModObj.comp_smul, ModObj.comp_smul, hu, comp_toUnit_assoc, comp_toUnit_assoc, mul_smul]
      · change s ≫ (d • (toUnit P.X ≫ z)) = z
        rw [ModObj.comp_smul, hs, one_smul, comp_toUnit_assoc, toUnit_unit, Category.id_comp])

end EquivariantMap
end Langlands.GroupScheme.FppfTorsor
