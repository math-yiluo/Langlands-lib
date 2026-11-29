import Langlands.GroupScheme.Descent.DatumRelation
import Langlands.AlgebraicGeometry.Picard.StructureKernelCohomologyBaseChange
import Langlands.AlgebraicGeometry.Modules.LineBundleFlatDescentStr
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Transport of an invariant ideal on the Čech relation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard.StructureKernelModule
open Langlands.AlgebraicGeometry.Picard.StructureKernelFlatBaseChange
open Langlands.AlgebraicGeometry.Picard.StructureKernelCohomologyBaseChange
open Langlands.Scheme.Modules
open Langlands.Scheme.Modules.LineBundleFlatDescent

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent

variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

/-- The inclusion into the structure module after pullback of an ideal module. -/
def idealPullbackInclusion (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (kernelModule I.subschemeι) ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.pullback f).map (kernelModuleι I.subschemeι) ≫ (pullbackUnitIso f).hom

private theorem comap_square (f : Y ⟶ X) :
    IsPullback ((I.comapIso f).hom ≫ pullback.snd f I.subschemeι)
      (I.comap f).subschemeι I.subschemeι f :=
  (IsPullback.of_hasPullback f I.subschemeι).flip.of_iso' (I.comapIso f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- The flat pullback of an actual ideal module is the module of the pulled-back ideal. -/
def idealPullbackIso (f : Y ⟶ X) [Flat f] :
    (Scheme.Modules.pullback f).obj (kernelModule I.subschemeι) ≅
      kernelModule (I.comap f).subschemeι :=
  kernelModuleFlatBaseChangeIso f I.subschemeι (I.comap f).subschemeι
    ((I.comapIso f).hom ≫ pullback.snd f I.subschemeι) (comap_square I f)

@[reassoc]
theorem idealPullbackIso_inclusion (f : Y ⟶ X) [Flat f] :
    (idealPullbackIso I f).hom ≫ kernelModuleι (I.comap f).subschemeι =
      idealPullbackInclusion I f :=
  kernelModuleFlatBaseChangeIso_ι I.subschemeι f (I.comap f).subschemeι
    ((I.comapIso f).hom ≫ pullback.snd f I.subschemeι) (comap_square I f)

theorem mono_idealPullbackInclusion (f : Y ⟶ X) [Flat f] :
    Mono (idealPullbackInclusion I f) := by
  have : Mono (kernelModuleι (I.comap f).subschemeι) :=
    mono_of_isLimit_fork (kernelModuleIsKernel (I.comap f).subschemeι)
  rw [← idealPullbackIso_inclusion I f]
  infer_instance

@[reassoc]
private theorem idealPullbackInclusion_comp {T : Scheme.{u}} (k : T ⟶ Y)
    (f : Y ⟶ X) (a : T ⟶ X) (ha : k ≫ f = a) :
    (compIso k f a ha (kernelModule I.subschemeι)).hom ≫ idealPullbackInclusion I a =
      (Scheme.Modules.pullback k).map (idealPullbackInclusion I f) ≫ (pullbackUnitIso k).hom := by
  subst a
  rw [compIso_rfl]
  simp only [Iso.app_hom, idealPullbackInclusion, Functor.map_comp, Category.assoc]
  rw [← pullbackUnitComposition _ _ _ k f,
    ← (Scheme.Modules.pullbackComp k f).hom.naturality_assoc]
  rfl

private def idealModuleCongr {J K : Y.IdealSheafData} (h : J = K) :
    kernelModule J.subschemeι ≅ kernelModule K.subschemeι :=
  eqToIso (congrArg (fun L : Y.IdealSheafData ↦ kernelModule L.subschemeι) h)

private theorem idealEq_inclusion {J K : Y.IdealSheafData} (h : J = K) :
    (idealModuleCongr h).hom ≫
      kernelModuleι K.subschemeι = kernelModuleι J.subschemeι := by
  subst K
  simp [idealModuleCongr]

namespace Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G) [Flat p]

private instance : Flat D.source :=
  MorphismProperty.of_isPullback (P := @Flat) D.source_pullback.flip
    (inferInstanceAs (Flat (pullback.fst p p)))

private instance : Flat D.target :=
  MorphismProperty.of_isPullback (P := @Flat) D.target_pullback.flip
    (inferInstanceAs (Flat (pullback.snd p p)))

/-- The two pullbacks of an invariant ideal module are canonically identified. -/
def invariantIdealIso (J : G.X.left.IdealSheafData)
    (hJ : J.comap D.source = J.comap D.target) :
    (Scheme.Modules.pullback D.source).obj (kernelModule J.subschemeι) ≅
      (Scheme.Modules.pullback D.target).obj (kernelModule J.subschemeι) :=
  idealPullbackIso J D.source ≪≫
    idealModuleCongr hJ ≪≫ (idealPullbackIso J D.target).symm

set_option maxHeartbeats 600000 in
/-- The identification on the Čech relation preserves the inclusions into the structure module. -/
@[reassoc]
theorem invariantIdealIso_inclusion (J : G.X.left.IdealSheafData)
    (hJ : J.comap D.source = J.comap D.target) :
    (D.invariantIdealIso J hJ).hom ≫ idealPullbackInclusion J D.target =
      idealPullbackInclusion J D.source := by
  have ht : (idealPullbackIso J D.target).inv ≫ idealPullbackInclusion J D.target =
      kernelModuleι (J.comap D.target).subschemeι := by
    rw [← idealPullbackIso_inclusion J D.target, Iso.inv_hom_id_assoc]
  simp only [invariantIdealIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, ht]
  rw [idealEq_inclusion hJ]
  exact idealPullbackIso_inclusion J D.source

variable (J : G.X.left.IdealSheafData) (hJ : J.comap D.source = J.comap D.target)

/-- The pullback of the ideal transport along a test-scheme relation arrow. -/
def idealTransportAlongArrow {T : Scheme.{u}} (r : T ⟶ D.relationScheme)
    {a b : T ⟶ G.X.left} (ha : r ≫ D.source = a) (hb : r ≫ D.target = b) :
    (Scheme.Modules.pullback a).obj (kernelModule J.subschemeι) ≅
      (Scheme.Modules.pullback b).obj (kernelModule J.subschemeι) :=
  CommonSourceCocycle.transport r D.source D.target a b ha hb (D.invariantIdealIso J hJ)

/-- Transport along any relation arrow preserves the pulled-back inclusions. -/
@[reassoc]
theorem idealTransportAlongArrow_inclusion {T : Scheme.{u}} (r : T ⟶ D.relationScheme)
    {a b : T ⟶ G.X.left} (ha : r ≫ D.source = a) (hb : r ≫ D.target = b) :
    (D.idealTransportAlongArrow J hJ r ha hb).hom ≫ idealPullbackInclusion J b =
      idealPullbackInclusion J a := by
  change tr r ha hb (D.invariantIdealIso J hJ).hom ≫ idealPullbackInclusion J b = _
  unfold tr
  simp only [Category.assoc]
  rw [idealPullbackInclusion_comp J r D.target b hb, ← Functor.map_comp_assoc,
    D.invariantIdealIso_inclusion J hJ, ← idealPullbackInclusion_comp J r D.source a ha,
    Iso.inv_hom_id_assoc]

/-- Transport along relation arrows commutes with arbitrary precomposition. -/
theorem idealTransportAlongArrow_precompose {T T' : Scheme.{u}} (k : T' ⟶ T)
    (r : T ⟶ D.relationScheme) (r' : T' ⟶ D.relationScheme) (hr : k ≫ r = r')
    {a b : T ⟶ G.X.left} {a' b' : T' ⟶ G.X.left}
    (ha : r ≫ D.source = a) (hb : r ≫ D.target = b)
    (ha' : k ≫ a = a') (hb' : k ≫ b = b')
    (ha'' : r' ≫ D.source = a') (hb'' : r' ≫ D.target = b') :
    D.idealTransportAlongArrow J hJ r' ha'' hb'' =
      (compIso k a a' ha' (kernelModule J.subschemeι)).symm ≪≫
        (Scheme.Modules.pullback k).mapIso (D.idealTransportAlongArrow J hJ r ha hb) ≪≫
          compIso k b b' hb' (kernelModule J.subschemeι) := by
  apply Iso.ext
  change tr r' ha'' hb'' (D.invariantIdealIso J hJ).hom =
    tr k ha' hb' (tr r ha hb (D.invariantIdealIso J hJ).hom)
  exact (tr_tr_eq r k hr ha hb ha' hb' ha'' hb'' _).symm

/-- Transport along a diagonal relation arrow is the identity. -/
theorem idealTransportAlongArrow_self {T : Scheme.{u}} (r : T ⟶ D.relationScheme)
    (a : T ⟶ G.X.left) (ha : r ≫ D.source = a) (hb : r ≫ D.target = a) :
    D.idealTransportAlongArrow J hJ r ha hb = Iso.refl _ := by
  obtain ⟨δ, hs, ht⟩ := D.relation_refl G.X.left (𝟙 _)
  have hδ : D.idealTransportAlongArrow J hJ δ hs ht = Iso.refl _ := by
    have : Mono (idealPullbackInclusion J (𝟙 G.X.left)) := mono_idealPullbackInclusion J _
    apply Iso.ext
    apply (cancel_mono (idealPullbackInclusion J (𝟙 G.X.left))).mp
    rw [D.idealTransportAlongArrow_inclusion J hJ, Iso.refl_hom, Category.id_comp]
  have hr : a ≫ δ = r := D.relation_hom_ext
    (by simp only [Category.assoc, hs, Category.comp_id, ha])
    (by simp only [Category.assoc, ht, Category.comp_id, hb])
  rw [D.idealTransportAlongArrow_precompose J hJ a δ r hr hs ht
    (Category.comp_id a) (Category.comp_id a) ha hb, hδ]
  simp

set_option maxHeartbeats 600000 in
/-- The ideal transports compose along composable Čech arrows. -/
theorem idealTransportAlongArrow_trans {T : Scheme.{u}} (a b c : T ⟶ G.X.left)
    (r₁ r₂ r₃ : T ⟶ D.relationScheme)
    (ha₁ : r₁ ≫ D.source = a) (hb₁ : r₁ ≫ D.target = b)
    (hb₂ : r₂ ≫ D.source = b) (hc₂ : r₂ ≫ D.target = c)
    (ha₃ : r₃ ≫ D.source = a) (hc₃ : r₃ ≫ D.target = c) :
    D.idealTransportAlongArrow J hJ r₁ ha₁ hb₁ ≪≫ D.idealTransportAlongArrow J hJ r₂ hb₂ hc₂ =
      D.idealTransportAlongArrow J hJ r₃ ha₃ hc₃ := by
  let q₁ := pullback.fst D.target D.source
  let q₂ := pullback.snd D.target D.source
  let x := q₁ ≫ D.source
  let y := q₁ ≫ D.target
  let z := q₂ ≫ D.target
  have hy : q₂ ≫ D.source = y := pullback.condition.symm
  obtain ⟨q₃, hqx', hqz'⟩ := D.relation_trans _ q₁ q₂ hy.symm
  have hqx : q₃ ≫ D.source = x := hqx'
  have hqz : q₃ ≫ D.target = z := hqz'
  have : Flat q₂ := inferInstanceAs (Flat (pullback.snd D.target D.source))
  have : Flat z := inferInstanceAs (Flat (q₂ ≫ D.target))
  have : Mono (idealPullbackInclusion J z) := mono_idealPullbackInclusion J z
  let e₁ := D.idealTransportAlongArrow J hJ q₁ (a := x) (b := y) rfl rfl
  let e₂ := D.idealTransportAlongArrow J hJ q₂ hy (b := z) rfl
  let e₃ := D.idealTransportAlongArrow J hJ q₃ hqx hqz
  have hcomp : e₁ ≪≫ e₂ = e₃ := by
    apply Iso.ext
    apply (cancel_mono (idealPullbackInclusion J z)).mp
    simp only [e₁, e₂, e₃, Iso.trans_hom, Category.assoc]
    rw [D.idealTransportAlongArrow_inclusion J hJ q₂ hy rfl,
      D.idealTransportAlongArrow_inclusion J hJ q₁ (a := x) (b := y) rfl rfl,
      D.idealTransportAlongArrow_inclusion J hJ q₃ hqx hqz]
  let k := pullback.lift r₁ r₂ (hb₁.trans hb₂.symm)
  have hk₁ : k ≫ q₁ = r₁ := pullback.lift_fst _ _ _
  have hk₂ : k ≫ q₂ = r₂ := pullback.lift_snd _ _ _
  have hkx : k ≫ x = a := by
    change k ≫ q₁ ≫ D.source = a
    rw [← Category.assoc, hk₁, ha₁]
  have hky : k ≫ y = b := by
    change k ≫ q₁ ≫ D.target = b
    rw [← Category.assoc, hk₁, hb₁]
  have hkz : k ≫ z = c := by
    change k ≫ q₂ ≫ D.target = c
    rw [← Category.assoc, hk₂, hc₂]
  have hk₃ : k ≫ q₃ = r₃ := D.relation_hom_ext
    (by simp only [Category.assoc, hqx, hkx, ha₃])
    (by simp only [Category.assoc, hqz, hkz, hc₃])
  rw [D.idealTransportAlongArrow_precompose J hJ k q₁ r₁ hk₁ rfl rfl hkx hky ha₁ hb₁,
    D.idealTransportAlongArrow_precompose J hJ k q₂ r₂ hk₂ hy rfl hky hkz hb₂ hc₂,
    D.idealTransportAlongArrow_precompose J hJ k q₃ r₃ hk₃ hqx hqz hkx hkz ha₃ hc₃]
  apply Iso.ext
  change tr k hkx hky e₁.hom ≫ tr k hky hkz e₂.hom = tr k hkx hkz e₃.hom
  rw [← tr_comp]
  exact congrArg (tr k hkx hkz) (congrArg Iso.hom hcomp)

end Datum

end Langlands.GroupScheme.Descent
