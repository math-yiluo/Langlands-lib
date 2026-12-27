import Langlands.GroupScheme.TorsorClassifyingStack.Models
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent of the functor of lifts over a represented target -/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace Langlands.Ngo.Hitchin.PicardLifts

variable {S : Scheme.{u}} {P : Over S} {F : Presheaf S} (π : F ⟶ (schemeYoneda S).obj P)
  {T : Over S} {V W : Over P.left}

/-- Structural map of the test as a point of the target. -/
def basePoint (P : Over S) (V : Over P.left) : (Over.map P.hom).obj V ⟶ P :=
  Over.homMk V.hom rfl

theorem basePoint_natural (f : W ⟶ V) :
    (Over.map P.hom).map f ≫ basePoint P V = basePoint P W :=
  Over.OverMorphism.ext f.w

/-- Over the target of a classification map, retain the classes over the given point. -/
def lifts : Presheaf P.left where
  obj V := {x : F.obj (op ((Over.map P.hom).obj V.unop)) //
    π.app _ x = ULift.up (basePoint P V.unop)}
  map {V W} f := ↾fun x => ⟨F.map ((Over.map P.hom).map f.unop).op x.val, by
    rw [π.naturality_apply, x.property]
    exact congrArg ULift.up (basePoint_natural f.unop)⟩
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ((Over.map P.hom).op ⋙ F).map_id_apply _ x.val
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ((Over.map P.hom).op ⋙ F).map_comp_apply f g x.val

def inclusion : lifts π ⟶ (Over.map P.hom).op ⋙ F where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

theorem isSheaf (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) F) :
    CategoryTheory.Presheaf.IsSheaf (fppfTopology P.left) (lifts π) := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    (((Scheme.fppfTopology.overMapPullback (Type (u+1)) P.hom).obj ⟨F, hF⟩).property)
  have hP := (isSheaf_iff_isSheaf_of_type _ _).mp
    (((Scheme.fppfTopology.overMapPullback (Type (u+1)) P.hom).obj
      ((schemeSheaf S).obj P)).property)
  rw [isSheaf_iff_isSheaf_of_type]
  intro V R hR x hx
  obtain ⟨t, ht, htu⟩ := hs R hR (x.map (inclusion π)) (hx.map (inclusion π))
  have h : π.app _ t = ULift.up (basePoint P V) := by
    apply (hP R hR).isSeparatedFor.ext
    intro W f hf
    let g := (Over.map P.hom).map f
    change ((schemeYoneda S).obj P).map g.op (π.app _ t) =
      ULift.up (g ≫ basePoint P V)
    rw [← π.naturality_apply, show F.map g.op t = (x f hf).val from ht f hf,
      (x f hf).property, basePoint_natural]
  refine ⟨⟨t, h⟩, ?_, ?_⟩
  · exact fun _ f hf => Subtype.ext (ht f hf)
  · exact fun z hz => Subtype.ext (htu z.val (hz.map (inclusion π)))

variable {π} {X : Over P.left} (r : (lifts π).RepresentableBy X)

private def universal : F.obj (op ((Over.map P.hom).obj X)) :=
  (r.homEquiv (𝟙 X)).val

private lemma value (f : V ⟶ X) :
    F.map ((Over.map P.hom).map f).op (universal r) = (r.homEquiv f).val :=
  congrArg Subtype.val (r.homEquiv_eq f).symm

private def testIso (a : T ⟶ P) :
    (Over.map P.hom).obj (Over.mk a.left) ≅ T :=
  Over.isoMk (Iso.refl _) (by simp [Over.w])

private lemma testIso_basePoint (a : T ⟶ P) :
    (testIso a).hom ≫ a = basePoint P (Over.mk a.left) :=
  Over.OverMorphism.ext (Category.id_comp _)

private theorem bijective (T : Over S) :
    Function.Bijective (fun f : T ⟶ (Over.map P.hom).obj X => F.map f.op (universal r)) := by
  constructor
  · intro f g e
    have w : f ≫ basePoint P X = g ≫ basePoint P X := by
      have h := congrArg (π.app (op T)) e
      dsimp only at h
      rw [π.naturality_apply, π.naturality_apply,
        show π.app _ (universal r) = ULift.up (basePoint P X) from
          (r.homEquiv (𝟙 X)).property] at h
      exact congrArg ULift.down h
    let a := f ≫ basePoint P X
    let f' : Over.mk a.left ⟶ X := Over.homMk f.left rfl
    let g' : Over.mk a.left ⟶ X := Over.homMk g.left (congrArg Over.Hom.left w.symm)
    have ee : f' = g' := by
      apply r.homEquiv.injective
      apply Subtype.ext
      rw [← value, ← value,
        show (Over.map P.hom).map f' = (testIso a).hom ≫ f from
          Over.OverMorphism.ext (Category.id_comp _).symm,
        show (Over.map P.hom).map g' = (testIso a).hom ≫ g from
          Over.OverMorphism.ext (Category.id_comp _).symm,
        op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (F.map (testIso a).hom.op) e
    have h := congrArg Over.Hom.left ee
    exact Over.OverMorphism.ext h
  · intro y
    let a : T ⟶ P := (π.app _ y).down
    let z : (lifts π).obj (op (Over.mk a.left)) :=
      ⟨F.map (testIso a).hom.op y, by
        rw [π.naturality_apply]
        exact congrArg ULift.up (testIso_basePoint a)⟩
    let f := r.homEquiv.symm z
    refine ⟨(testIso a).inv ≫ (Over.map P.hom).map f, ?_⟩
    change F.map ((testIso a).inv ≫ (Over.map P.hom).map f).op (universal r) = y
    rw [op_comp, Functor.map_comp_apply, value, show r.homEquiv f = z from
      r.homEquiv.apply_symm_apply _]
    change F.map (testIso a).inv.op (F.map (testIso a).hom.op y) = y
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply]

/-- A representation over the target represents the original presheaf over the base. -/
def representation : F.RepresentableBy ((Over.map P.hom).obj X) where
  homEquiv := Equiv.ofBijective _ (bijective r _)
  homEquiv_comp f g := by
    change F.map (f ≫ g).op (universal r) = F.map f.op (F.map g.op (universal r))
    rw [op_comp, Functor.map_comp_apply]

private def sieve (π : F ⟶ (schemeYoneda S).obj P) : Sieve P.left :=
  Sieve.overEquiv P (CategoryTheory.Presheaf.imageSieve π
    (U := P) (ULift.up.{u+1} (𝟙 P)))

private theorem lift_mem {U : Scheme.{u}} {b : U ⟶ P.left} (hb : sieve π b) :
    Nonempty ((lifts π).obj (op (Over.mk b))) := by
  rw [sieve, Sieve.overEquiv_iff] at hb
  obtain ⟨z, hz⟩ := hb
  refine ⟨⟨z, ?_⟩⟩
  exact hz.trans (congrArg ULift.up (Category.comp_id (basePoint P (Over.mk b))))

/-- A smooth affine model after each local lift gives a smooth representation on the
original base when the target is smooth and the map is locally surjective. -/
theorem smooth_representation (hP : Smooth P.hom)
    (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) F)
    (hπ : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) π)
    (d : ∀ {U : Scheme.{u}} (b : U ⟶ P.left), (lifts π).obj (op (Over.mk b)) →
      ∃ M : DescentModel.Model ((Over.map b).op ⋙ lifts π), Smooth M.X.hom) :
    ∃ Z : Over S, Smooth Z.hom ∧ Nonempty (F.RepresentableBy Z) := by
  have hR : sieve π ∈ Scheme.fppfTopology P.left :=
    hπ.imageSieve_mem (U := P) (ULift.up.{u+1} (𝟙 P))
  let N := fun {U : Scheme.{u}} (b : U ⟶ P.left) (hb : sieve π b) =>
    (d b (Classical.choice (lift_mem hb))).choose
  obtain ⟨Z, ⟨e⟩, _⟩ := DescentModel.exists_representation (isSheaf π hF) hR N
  have : Smooth Z.hom := DescentModel.property @Smooth hR Z
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _) e) N
    (fun b hb => (d b (Classical.choice (lift_mem hb))).choose_spec)
  exact ⟨(Over.map P.hom).obj Z, inferInstanceAs (Smooth (Z.hom ≫ P.hom)), ⟨representation e⟩⟩

end Langlands.Ngo.Hitchin.PicardLifts
