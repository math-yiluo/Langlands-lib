import Langlands.Stabilization.Ordinary.RealizedArch
import Langlands.Stabilization.Ordinary.RealizedTestsSmooth
import Langlands.Stabilization.Ordinary.LiftProof
import Langlands.Stabilization.Ordinary.RealizedFitsProof
import Langlands.Stabilization.Ordinary.RealizedEnlargement
import Langlands.Stabilization.Ordinary.RealizedUnits
import Langlands.Stabilization.Ordinary.RealizedDomains

/-! # From ordinary transfer tensors to height tests and projected tests -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedComparison

open RealizedTests RealizedLevels HeightRows

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
  {V W : Finset (Place F)} (Lv : TransferLevels G) (ζ : Z.Character)
  (ha : ∀ w, Sum.inl w ∈ V)

/-- The geometric model with the prescribed compact levels at infinity. -/
def model : HeckeModel Z ζ Lv V ha :=
  heckeModel Lv ζ ha (smooth F G Z ζ Lv V)

/-- Restriction of ordinary tensors to the geometric height domain. -/
def toHeight : (Lv.tests ζ).At V →ₗ[ℂ] (model Lv ζ ha).tests.space :=
  toHecke (model Lv ζ ha).smooth (model Lv ζ ha).compact ha
    (model Lv ζ ha).center (model Lv ζ ha).K (model Lv ζ ha).compatible

theorem toHeight_surjective : Function.Surjective (toHeight Lv ζ ha) :=
  toHecke_surjective _ _ (RealizedTests.lift F G Z ζ Lv V) ha _ _ _

theorem toHeight_apply (t : (Lv.tests ζ).At V) :
    (toHeight Lv ζ ha t).val = (LocalLabels.ofLevels Lv ζ).geometric ha Z t := rfl

section Enlargement

variable (h : V ⊆ W)
  (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)

/-- Geometric enlargement by the prescribed units, on the entire Hecke space. -/
def enlargeHeight :
    (model Lv ζ ha).tests.space →ₗ[ℂ] (model Lv ζ (V := W) (fun w => h (ha w))).tests.space where
  toFun f := ⟨enlarge Lv ζ h f.val, by
    obtain ⟨t, rfl⟩ := toHeight_surjective Lv ζ ha f
    rw [toHeight_apply, ← geometric_transition Lv ζ h ha hg]
    exact (toHeight Lv ζ (V := W) (fun w => h (ha w))
      (transition (Lv.tests ζ).unit (blocks_mono h) t)).property⟩
  map_add' f g := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_add, Pi.add_apply, enlarge]
    split <;> simp [add_mul]
  map_smul' c f := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, enlarge]
    split <;> simp [mul_assoc]

theorem enlargeHeight_toHeight (t : (Lv.tests ζ).At V) :
    enlargeHeight Lv ζ ha h hg (toHeight Lv ζ ha t) =
      toHeight Lv ζ (V := W) (fun w => h (ha w))
        (transition (Lv.tests ζ).unit (blocks_mono h) t) :=
  Subtype.ext (geometric_transition Lv ζ h ha hg t).symm

end Enlargement

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

section Component

variable {Lv ζ} {i : G.Index} {A : CentralDatum F (G.component i).G}
  (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
  (L : A.Level) (hL : ∀ w, Sum.inl w ∈ L.V)

private theorem eval_component (t : (Lv.tests ζ).At L.V) :
    (fun y => (toHeight Lv ζ hL t).val ⟨G.indices L.V i, (domainEquiv hA hL).symm y⟩) =
      (realize (fitsStatement F G Z ζ Lv) hA hK L hL t).val := by
  funext y
  obtain ⟨x, rfl⟩ := (domainEquiv hA hL).surjective y
  rw [MulEquiv.symm_apply_apply]
  exact (level_domainEquiv Lv hA L hL t x).symm

/-- Restrict a height test to one global component in the coordinates of the
central datum. This map uses no choice of tensor representative. -/
def component : (model Lv ζ hL).tests.space →ₗ[ℂ] L.space where
  toFun f := ⟨fun y => f.val ⟨G.indices L.V i, (domainEquiv hA hL).symm y⟩, by
    obtain ⟨t, rfl⟩ := toHeight_surjective Lv ζ hL f
    rw [eval_component hA hK L hL t]
    exact (realize (fitsStatement F G Z ζ Lv) hA hK L hL t).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem component_apply (f : (model Lv ζ hL).tests.space) (y : localDomain L.V A.Z) :
    (component hA hK L hL f).val y =
      f.val ⟨G.indices L.V i, (domainEquiv hA hL).symm y⟩ := rfl

theorem component_toHeight (t : (Lv.tests ζ).At L.V) :
    component hA hK L hL (toHeight Lv ζ hL t) =
      realize (fitsStatement F G Z ζ Lv) hA hK L hL t :=
  Subtype.ext (eval_component hA hK L hL t)

theorem adelic_enlargeHeight {M : A.Level} (h : L.V ⊆ M.V)
    (hl : OutsideFits (coordinates Lv ζ) i L) (hm : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (model Lv ζ hL).tests.space) :
    (M.adelic (component hA hK M (fun w => h (hL w)) (enlargeHeight Lv ζ hL h hg f))).val =
      (L.adelic (component hA hK L hL f)).val := by
  obtain ⟨t, rfl⟩ := toHeight_surjective Lv ζ hL f
  rw [enlargeHeight_toHeight, component_toHeight, component_toHeight]
  exact adelic_transition _ hA hK (enlargement F G Z ζ Lv) h hL hl hm hg t

theorem lift_enlargeHeight {M : A.Level} (h : L.V ⊆ M.V)
    (hl : OutsideFits (coordinates Lv ζ) i L) (hm : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (model Lv ζ hL).tests.space) :
    M.lift (component hA hK M (fun w => h (hL w)) (enlargeHeight Lv ζ hL h hg f)) =
      L.lift (component hA hK L hL f) :=
  M.lift_eq L (adelic_enlargeHeight hA hK L hL h hl hm hg f)

end Component

section Transfer

variable {S : Setting F} {d : S.Datum} {Z₀ : GlobalCentralTorus S.G}
  {R : Realization d} {ζ₀ : Z₀.Character} (T : TransferSetup R ζ₀)

/-- The source and target maps in the original transfer coordinates. -/
abbrev source (ha : ∀ w, Sum.inl w ∈ V) :=
  HeckeModel.source T (model T.sourceLevels ζ₀ ha)

abbrev target (ha : ∀ w, Sum.inl w ∈ V) :=
  HeckeModel.target T (model T.targetLevels T.targetCharacter ha)

theorem source_tprod (f : ∀ b : ↥(blocks V), T.source.Local b) (x : Z₀.Domain V) :
    (source T ha (PiTensorProduct.tprod ℂ f)).val x =
      ∏ b : ↥(blocks V), sourceBlock T V ha b.val b.property (f b) x := by
  rw [source, HeckeModel.source_apply, sourceRealize_tprod]

theorem target_tprod (f : ∀ b : ↥(blocks V), T.target.Local b) (x : T.central.torus.Domain V) :
    (target T ha (PiTensorProduct.tprod ℂ f)).val x =
      ∏ b : ↥(blocks V), targetBlock T V ha b.val b.property (f b) x := by
  rw [target, HeckeModel.target_apply, targetRealize_tprod]

theorem source_surjective : Function.Surjective (source T ha) :=
  toHeight_surjective T.sourceLevels ζ₀ ha

theorem target_range (f : (model T.targetLevels T.targetCharacter ha).tests.space) :
    f ∈ LinearMap.range (target T ha) ↔ OnTarget T V f.val :=
  HeckeModel.mem_range_target _ (RealizedTests.lift F _ _ _ _ _) f

theorem target_surjective [Subsingleton T.aux.H.Index] : Function.Surjective (target T ha) :=
  HeckeModel.target_surjective _ (RealizedTests.lift F _ _ _ _ _)

theorem target_transition (h : V ⊆ W)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → T.target.Good p)
    (g : T.target.At V) :
    enlargeHeight T.targetLevels T.targetCharacter ha h
        (fun p hp hn => (Target.good_iff T p).mpr (hg p hp hn)) (target T ha g) =
      target T (V := W) (fun w => h (ha w)) (transition T.target.unit (blocks_mono h) g) :=
  Subtype.ext (TargetLevels.geometric_transition T h ha hg g).symm

theorem component_target {B : CentralDatum F (T.aux.H.component T.aux.index).G}
    (hB : Matches T.central.torus T.targetCharacter T.aux.index B)
    (hK : ArchFits (coordinates T.targetLevels T.targetCharacter) T.aux.index B)
    (M : B.Level) (hm : ∀ w, Sum.inl w ∈ M.V) (t : T.target.At M.V) :
    component hB hK M hm (target T hm t) =
      Target.realize T (fitsStatement F _ _ _ _) hB hK M hm t :=
  component_toHeight hB hK M hm (TargetLevels.toLevels T M.V t)

end Transfer
end Langlands.Stabilization.Ordinary.RealizedComparison
