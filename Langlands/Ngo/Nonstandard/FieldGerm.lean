import Langlands.Ngo.Nonstandard.SectionOver
import Langlands.Ngo.Nonstandard.ResidueMonodromy
import Langlands.AlgebraicGeometry.CondensedQbarSpecializationProof

/-! # Pullback of field vectors represented by germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

variable {ℓ : ℕ} [Fact ℓ.Prime] {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "T" => Spec (CommRingCat.of Ω)

/-- The field vector of a section along a lift to a weakly étale neighbourhood. -/
def fieldGerm (t : T ⟶ B) (N : Modules ℓ B) (V : B.ProEt)
    (b : T ⟶ V.left) (hb : b ≫ V.hom = t) (m : N.X.obj.obj (op V)) :
    (fieldFiber Ω ℓ).obj ((t)^*⟦Λ⟧.obj N) :=
  ((CondensedRing.upperStarForgetIso Λ t).hom.app N).hom.app (op (ProEt.mk (𝟙 T)))
    (((t)^*[Ab.{u+1}].obj N.X).obj.map (overLift V b hb).op
      (((upperStarLowerStarAdjunction Ab.{u+1} t).unit.app N.X).hom.app (op V) m))

private def fieldΓ (M : Modules ℓ T) (v : (fieldFiber Ω ℓ).obj M) :
    (Sheaf.Γ _ Ab.{u+1}).obj M.X :=
  (Sheaf.ΓNatIsoSheafSections _ _ (ProEt.isTerminalMkId T)).inv.app M.X v

private lemma fieldΓ_injective (M : Modules ℓ T) : Function.Injective (fieldΓ M) := by
  let i := (Sheaf.ΓNatIsoSheafSections _ Ab.{u+1} (ProEt.isTerminalMkId T)).app M.X
  exact (ConcreteCategory.bijective_of_isIso i.inv).1

private lemma fieldΓ_section (M : Modules ℓ T) (w : 𝟙_ (Modules ℓ T) ⟶ M) :
    fieldΓ M (fieldSectionValue ℓ Ω M w) = sectionΓ ℓ w := rfl

private lemma fieldΓ_germ (t : T ⟶ B) (N : Modules ℓ B) (V : B.ProEt)
    (b : T ⟶ V.left) (hb : b ≫ V.hom = t) (m : N.X.obj.obj (op V)) :
    sectionOverΓ t N (germ Ab.{u+1} t N.X (overLift V b hb) m) =
      fieldΓ ((t)^*⟦Λ⟧.obj N) (fieldGerm t N V b hb m) := by
  let g := (CondensedRing.upperStarForgetIso Λ t).hom.app N
  let x := ((t)^*[Ab.{u+1}].obj N.X).obj.map (overLift V b hb).op
    (((upperStarLowerStarAdjunction Ab.{u+1} t).unit.app N.X).hom.app (op V) m)
  have e := (Sheaf.ΓNatIsoSheafSections _ _ (ProEt.isTerminalMkId T)).inv.naturality g
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.symm) x

/-- Pulling back the vector of a germ acts by precomposing its lift. -/
lemma fieldPull_germ (t : T ⟶ B) (a : T ⟶ T) (h : a ≫ t = t)
    (N : Modules ℓ B) (V : B.ProEt) (b : T ⟶ V.left) (hb : b ≫ V.hom = t)
    (hab : (a ≫ b) ≫ V.hom = t) (m : N.X.obj.obj (op V)) :
    fieldPull t a h N (fieldGerm t N V b hb m) = fieldGerm t N V (a ≫ b) hab m := by
  let M := (t)^*⟦Λ⟧.obj N
  let w := (fieldSectionValue ℓ Ω M).symm (fieldGerm t N V b hb m)
  let z := germ Ab.{u+1} t N.X (overLift V b hb) m
  have hz : sectionOverΓ t N z = sectionΓ ℓ w := by
    refine (fieldΓ_germ t N V b hb m).trans ?_
    exact (congrArg (fieldΓ M) ((fieldSectionValue ℓ Ω M).apply_symm_apply _).symm).trans
      (fieldΓ_section M w)
  have hh := sectionOverΓ_resOver a h N w z hz
  have he := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (germ_resOver N.X V b hb a h hab)) m
  apply fieldΓ_injective M
  exact (fieldΓ_section M (CondensedRing.upperStarSectionMap Λ a h N w)).trans
    (hh.symm.trans ((congrArg (fun v => sectionOverΓ t N v) he).trans
      (fieldΓ_germ t N V (a ≫ b) hab m)))

private lemma fieldPullAt_germ (t : T ⟶ B) (a : T ⟶ T) (h : a ≫ t = t)
    {G : Modules ℓ B ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : G ≅ (t)^*⟦Λ⟧ ⋙ fieldFiber Ω ℓ)
    (N : Modules ℓ B) (V : B.ProEt) (b : T ⟶ V.left) (hb : b ≫ V.hom = t)
    (hab : (a ≫ b) ≫ V.hom = t) (m : N.X.obj.obj (op V)) (v v' : G.obj N)
    (hv : e.hom.app N v = fieldGerm t N V b hb m)
    (hv' : e.hom.app N v' = fieldGerm t N V (a ≫ b) hab m) :
    fieldPullAt t a h e N v = v' := by
  rw [fieldPullAt, hv, fieldPull_germ t a h N V b hb hab m, ← hv']
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom_inv_id_app N)) v'

section Residue
open Langlands.AlgebraicGeometry

private def liftValue (t : T ⟶ B) (N : Modules ℓ B)
    (V : B.ProEt) (b : Over.mk t ⟶ (ProEt.forget B).obj V) (m : N.X.obj.obj (op V)) :
    ((t)^*[Ab.{u+1}].obj N.X).obj.obj (op (ProEt.mk (𝟙 T))) :=
  ((t)^*[Ab.{u+1}].obj N.X).obj.map (geometricProEtaleSection t V b).op
    (((upperStarLowerStarAdjunction Ab.{u+1} t).unit.app N.X).hom.app (op V) m)

private def forgetAt (ℓ : ℕ) [Fact ℓ.Prime] (t : T ⟶ B) :
    Mod.forget (coeff ℓ B) ⋙ (t)^*[Ab.{u+1}] ⋙ sheafToPresheaf (ProEt.topology T) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T))) ≅
    ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ) ⋙ forget₂ _ Ab.{u+1} := by
  let E := sheafToPresheaf (ProEt.topology T) Ab.{u+1} ⋙
    (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T)))
  let G := CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t
  exact (Functor.associator (Mod.forget (coeff ℓ B)) (upperStar Ab.{u+1} t) E).symm ≪≫
    Functor.isoWhiskerRight
      (CondensedRing.upperStarForgetIso (Profinite.padicAlgClRingObj ℓ) t) E ≪≫
    Functor.associator G (Mod.forget (coeff ℓ T)) E ≪≫
    Functor.isoWhiskerLeft G (fieldFiberForgetIso ℓ Ω) ≪≫
    (Functor.associator G (fieldFiber Ω ℓ) (forget₂ _ Ab.{u+1})).symm

private lemma transport_lift (t : T ⟶ B) (a : T ⟶ T) (h : a ≫ t = t)
    {G : Modules ℓ B ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : G ≅ (t)^*⟦Λ⟧ ⋙ fieldFiber Ω ℓ)
    (J : Mod.forget (coeff ℓ B) ⋙ (t)^*[Ab.{u+1}] ⋙ sheafToPresheaf (ProEt.topology T) Ab ⋙
      (evaluation _ Ab).obj (op (ProEt.mk (𝟙 T))) ≅ G ⋙ forget₂ _ Ab.{u+1})
    (hJ : J ≪≫ Functor.isoWhiskerRight e (forget₂ _ Ab.{u+1}) = forgetAt ℓ t)
    (N : Modules ℓ B) (V : B.ProEt) (b : Over.mk t ⟶ (ProEt.forget B).obj V)
    (m : N.X.obj.obj (op V)) :
    fieldPullAt t a h e N (J.hom.app N (liftValue t N V b m)) =
      J.hom.app N (liftValue t N V ((Over.homMk a h : Over.mk t ⟶ Over.mk t) ≫ b) m) := by
  let b' : Over.mk t ⟶ (ProEt.forget B).obj V := (Over.homMk a h : Over.mk t ⟶ Over.mk t) ≫ b
  have hj (z : ((t)^*[Ab.{u+1}].obj N.X).obj.obj (op (ProEt.mk (𝟙 T)))) :
      e.hom.app N (J.hom.app N z) = (forgetAt ℓ t).hom.app N z :=
    congrArg (fun i => i.hom.app N z) hJ
  exact fieldPullAt_germ t a h e N V b.left (Over.w b) (Over.w b') m _ _
    (hj (liftValue t N V b m)) (hj (liftValue t N V b' m))

private lemma germ_value (x : B) (N : Modules ℓ B) (V : B.ProEt)
    (b : (residueProEtalePoint B x).fiber.obj V) (m : N.X.obj.obj (op V)) :
    condensedQbarGerm ℓ B x N V b m = (geometricFiberForgetIso ℓ B x).hom.app N
      (liftValue (geometricPoint B x) N V b.down m) := rfl

unseal CondensedQbarGeometricEvaluation.fiber

private def asField (x : B) (ℓ : ℕ) [Fact ℓ.Prime] :
    CondensedQbarGeometricEvaluation.fiber ℓ B x ≅
      (geometricPoint B x)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
        fieldFiber (AlgebraicClosure (B.residueField x)) ℓ :=
  Iso.refl _

set_option maxHeartbeats 150000

private lemma asField_forget (ℓ : ℕ) [Fact ℓ.Prime] (x : B) :
    geometricFiberForgetIso ℓ B x ≪≫ Functor.isoWhiskerRight (asField x ℓ) (forget₂ _ Ab.{u+1}) =
      forgetAt ℓ (geometricPoint B x) := by
  unfold asField
  rw [Functor.isoWhiskerRight_refl, Iso.trans_refl]
  rfl

private lemma pull_explicit (x : B) (σ : ResidueGalois B x) (N : Modules ℓ B) :
    residuePull x σ N = fieldPullAt (geometricPoint B x) _ (genericSpecMap_over x σ)
      (asField x ℓ) N := rfl

private lemma point_explicit (x : B) (σ : ResidueGalois B x) (V : B.ProEt)
    (b : (residueProEtalePoint B x).fiber.obj V) :
    ((residueGaloisPointMap B x σ).hom.app V b).down =
      (Over.homMk _ (genericSpecMap_over x σ) :
        Over.mk (geometricPoint B x) ⟶ Over.mk (geometricPoint B x)) ≫ b.down := rfl

private lemma residuePull_lift (x : B) (σ : ResidueGalois B x) (N : Modules ℓ B) (V : B.ProEt)
    (b : (residueProEtalePoint B x).fiber.obj V) (m : N.X.obj.obj (op V)) :
    residuePull x σ N ((geometricFiberForgetIso ℓ B x).hom.app N
      (liftValue (geometricPoint B x) N V b.down m)) =
      (geometricFiberForgetIso ℓ B x).hom.app N (liftValue (geometricPoint B x) N V
        ((residueGaloisPointMap B x σ).hom.app V b).down m) := by
  rw [pull_explicit, point_explicit]
  exact transport_lift (geometricPoint B x) _ (genericSpecMap_over x σ) (asField x ℓ)
    (geometricFiberForgetIso ℓ B x) (asField_forget ℓ x) N V b.down m

/-- On the chosen geometric fibre, pullback acts on germs by the residue site map. -/
theorem residuePull_germ (x : B) (σ : ResidueGalois B x) (N : Modules ℓ B) (V : B.ProEt)
    (b : (residueProEtalePoint B x).fiber.obj V) (m : N.X.obj.obj (op V)) :
    residuePull x σ N (condensedQbarGerm ℓ B x N V b m) =
      condensedQbarGerm ℓ B x N V ((residueGaloisPointMap B x σ).hom.app V b) m := by
  exact (congrArg (residuePull x σ N) (germ_value x N V b m)).trans
    ((residuePull_lift x σ N V b m).trans (germ_value x N V _ m).symm)

end Residue

open Langlands.AlgebraicGeometry

/-- The Galois representation defined by transport of germs is computed by pullback of
module sections. -/
theorem residuePull_eq_action [TopologicalSpace.NoetherianSpace B] (x : B) (N : Modules ℓ B)
    {ρ : Representation (PadicAlgCl ℓ) (ResidueGalois B x)
      ((CondensedQbarGeometricEvaluation.fiber ℓ B x).obj N)}
    (hρ : IsCondensedQbarGaloisAction ℓ B x N ρ)
    (σ : ResidueGalois B x) (z : (CondensedQbarGeometricEvaluation.fiber ℓ B x).obj N) :
    residuePull x σ N z = ρ σ z := by
  obtain ⟨V, b, m, hm⟩ := (condensedQbarSpecialization ℓ B).1 x N z
  obtain ⟨α, hα, e⟩ := hρ σ
  subst z
  refine (residuePull_germ x σ N V b m).trans ?_
  rw [e]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hα N V b).symm) m

end Langlands.Ngo.Nonstandard
