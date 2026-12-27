import Langlands.Ngo.Nonstandard.FieldGerm
import Langlands.Ngo.Nonstandard.FieldTransport

/-! # Transport of germs across isomorphic geometric points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

variable {ℓ : ℕ} [Fact ℓ.Prime] {B : Scheme.{u}} {K L : Type u}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "S" => Spec (CommRingCat.of L)
local notation "T" => Spec (CommRingCat.of K)

/-- A field germ is represented by a given module section precisely when
the corresponding abelian global sections agree. -/
theorem fieldGerm_section (t : T ⟶ B) (N : Modules ℓ B) (V : B.ProEt)
    (b : T ⟶ V.left) (hb : b ≫ V.hom = t) (m : N.X.obj.obj (op V))
    (w : 𝟙_ (Modules ℓ T) ⟶ (t)^*⟦Λ⟧.obj N) :
    fieldGerm t N V b hb m = fieldSectionValue ℓ K _ w ↔
    sectionOverΓ t N (germ Ab.{u+1} t N.X (overLift V b hb) m) = sectionΓ ℓ w := by
  let G := Sheaf.ΓNatIsoSheafSections (ProEt.topology T) Ab.{u+1} (ProEt.isTerminalMkId T)
  let i := G.app ((t)^*⟦Λ⟧.obj N).X
  let f := (CondensedRing.upperStarForgetIso Λ t).hom.app N
  let x := ((t)^*[Ab.{u+1}].obj N.X).obj.map (overLift V b hb).op
    (((upperStarLowerStarAdjunction Ab.{u+1} t).unit.app N.X).hom.app (op V) m)
  have e : sectionOverΓ t N (germ Ab.{u+1} t N.X (overLift V b hb) m) =
      i.inv (fieldGerm t N V b hb m) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (G.inv.naturality f).symm) x
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso i.inv).1.eq_iff.symm

variable {t : Spec (CommRingCat.of K) ⟶ B} {s : Spec (CommRingCat.of L) ⟶ B}
    (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [IsIso a] (h : a ≫ t = s)

theorem fieldTransport_germ (N : Modules ℓ B) (V : B.ProEt)
    (b : T ⟶ V.left) (hb : b ≫ V.hom = t) (hab : (a ≫ b) ≫ V.hom = s)
    (m : N.X.obj.obj (op V)) :
    fieldTransport a h N (fieldGerm t N V b hb m) = fieldGerm s N V (a ≫ b) hab m := by
  obtain ⟨w, hw⟩ := (fieldSectionValue ℓ K _).surjective (fieldGerm t N V b hb m)
  rw [← hw, fieldTransport_section, eq_comm, fieldGerm_section]
  have hz := (fieldGerm_section t N V b hb m w).mp hw.symm
  have e := sectionOverΓ_resOver a h N w _ hz
  have he := ConcreteCategory.congr_hom (germ_resOver N.X V b hb a h hab) m
  exact (congrArg (fun v => sectionOverΓ s N v) he.symm).trans e

omit [IsIso a] [IsAlgClosed K] [IsAlgClosed L] in
private theorem transfer_map {N N' : Modules ℓ B} (f : N ⟶ N')
    (v : 𝟙_ (Modules ℓ T) ⟶ (t)^*⟦Λ⟧.obj N) :
    CondensedRing.upperStarSectionMap Λ a h N v ≫ (s)^*⟦Λ⟧.map f =
      CondensedRing.upperStarSectionMap Λ a h N' (v ≫ (t)^*⟦Λ⟧.map f) := by
  subst s
  simp only [CondensedRing.upperStarSectionMap, eqToHom_refl, Category.comp_id,
    Category.assoc, Functor.map_comp]
  rw [← (CondensedRing.upperStarComp Λ a t).inv.naturality f]
  rfl

theorem fieldTransport_map {N N' : Modules ℓ B} (f : N ⟶ N')
    (v : (fieldFiber K ℓ).obj ((t)^*⟦Λ⟧.obj N)) :
    fieldTransport a h N' ((fieldFiber K ℓ).map ((t)^*⟦Λ⟧.map f) v) =
      (fieldFiber L ℓ).map ((s)^*⟦Λ⟧.map f) (fieldTransport a h N v) := by
  obtain ⟨v, rfl⟩ := (fieldSectionValue ℓ K _).surjective v
  rw [← fieldSectionValue_comp, fieldTransport_section, fieldTransport_section,
    ← fieldSectionValue_comp, transfer_map]

/-- The linear isomorphisms from transport along a field isomorphism
assemble into a natural comparison of geometric evaluations. -/
def fieldTransportIso (ℓ : ℕ) [Fact ℓ.Prime] :
    (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber K ℓ ≅
      (s)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber L ℓ :=
  NatIso.ofComponents (fun N => (fieldTransport a h N).toModuleIso)
    (fun {N N'} f => by
      apply ModuleCat.hom_ext
      ext v
      exact fieldTransport_map a h f v)

end Langlands.Ngo.Nonstandard
