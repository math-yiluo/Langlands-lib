import Langlands.Endoscopy.Weighted.CurveFrameGluing
import Langlands.GroupScheme.TorsorExcisionPoints

/-! # Changing coefficients in the frame presentation of a torsor -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Weighted.FrameDiagram

variable {S : Scheme.{u}} {Y : Over S} {ι₀ : Type v} (L : FrameDiagram Y.left ι₀)
  (f : Y ⟶ Y)

/-- An endomorphism over the base inducing compatible maps on all frame tests. -/
structure Change where
  generic : (Over.map f.left).obj L.generic ⟶ L.generic
  disc : ∀ i, (Over.map f.left).obj (L.disc i) ⟶ L.disc i
  puncture : ∀ i, (Over.map f.left).obj (L.puncture i) ⟶ L.puncture i
  field : ∀ i, (Over.map f.left).map (L.field i) ≫ generic = puncture i ≫ L.field i
  incl : ∀ i, (Over.map f.left).map (L.incl i) ≫ disc i = puncture i ≫ L.incl i

namespace Change
variable {L f} (C : Change L f) (G : GroupScheme S) {T W : Over Y.left}
  (u₁ : (Over.map f.left).obj T ⟶ T) (u₂ : (Over.map f.left).obj W ⟶ W)

local notation "H₀" => Functor.obj (baseChange Y.hom) G

/-- The map on the test scheme viewed over the original base. -/
def down : (Over.map Y.hom).obj T ⟶ (Over.map Y.hom).obj T :=
  Over.homMk u₁.left (by
    change u₁.left ≫ T.hom ≫ Y.hom = T.hom ≫ Y.hom
    rw [← Category.assoc, Over.w]
    change (T.hom ≫ f.left) ≫ Y.hom = _
    rw [Category.assoc,Over.w])

/-- Pull back group sections using their values over the original base. -/
def scalar : (T ⟶ (H₀).X) →* (T ⟶ (H₀).X) where
  toFun a := (baseChangePointsEquiv Y.hom G T).symm
    (down u₁ ≫ baseChangePointsEquiv Y.hom G T a)
  map_one' := by rw [map_one,MonObj.comp_one,map_one]
  map_mul' _ _ := by rw [map_mul,MonObj.comp_mul,map_mul]

theorem scalar_down (a : T ⟶ (H₀).X) :
    baseChangePointsEquiv Y.hom G T (scalar G u₁ a) = down u₁ ≫ baseChangePointsEquiv Y.hom G T a :=
  MulEquiv.apply_symm_apply _ _

theorem scalar_comp (j : W ⟶ T) (h : (Over.map f.left).map j ≫ u₁ = u₂ ≫ j)
    (a : T ⟶ (H₀).X) : j ≫ scalar G u₁ a = scalar G u₂ (j ≫ a) := by
  apply (baseChangePointsEquiv Y.hom G W).injective
  rw [baseChangePointsEquiv_naturality,scalar_down,scalar_down,baseChangePointsEquiv_naturality,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Over.OverMorphism.ext (congrArg (fun t => t.left) h))

variable {G} (F : Fiber G Y)

/-- Transport the frame to the reindexed torsor. -/
def sectionMap (p : T ⟶ F.X) : T ⟶ ((reindex G f).obj F).X :=
  (F.pullbackPointsEquiv f.left T).symm (u₁ ≫ p)

theorem sectionMap_comp (j : W ⟶ T) (h : (Over.map f.left).map j ≫ u₁ = u₂ ≫ j)
    (p : T ⟶ F.X) : j ≫ sectionMap u₁ F p = sectionMap u₂ F (j ≫ p) := by
  apply (F.pullbackPointsEquiv f.left W).injective
  unfold sectionMap
  rw [F.pullbackPointsEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    ← Category.assoc,h,Category.assoc]

theorem scalar_compare (a : T ⟶ (H₀).X) :
    baseChangePointsEquiv f.left H₀ T (scalar G u₁ a ≫ (groupComparison G f).inv.hom.hom) =
      u₁ ≫ a := by
  apply (baseChangePointsEquiv Y.hom G _).injective
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left,baseChangePointsEquiv_left,Over.comp_left,Category.assoc,
    Category.assoc,groupComparison,Descent.pullbackComparison_inv_fst]
  exact (congrArg (fun t => t.left) (scalar_down G u₁ a)).trans (Category.assoc _ _ _).symm

theorem sectionMap_smul (a : T ⟶ (H₀).X) (p : T ⟶ F.X) :
    scalar G u₁ a • sectionMap u₁ F p = sectionMap u₁ F (a • p) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (Excision.proj_smul F f T (scalar G u₁ a) (sectionMap u₁ F p)).trans ?_
    change _ = (F.pullbackPointsEquiv f.left T (sectionMap u₁ F (a • p))).left
    rw [scalar_compare]
    unfold sectionMap
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,ModObj.comp_smul]
  · exact (Over.w _).trans (Over.w _).symm

variable (G)

/-- Apply the compatible changes on the punctures. -/
def loops : L.Loops H₀ →* L.Loops H₀ where
  toFun a i := scalar G (C.puncture i) (a i)
  map_one' := funext fun i => map_one (scalar G (C.puncture i))
  map_mul' a b := funext fun i => map_mul (scalar G (C.puncture i)) (a i) (b i)

theorem loops_mem (a : L.adelic H₀) : C.loops G a.val ∈ L.adelic H₀ := by
  have ha := a.property
  change ∀ᶠ i in cofinite, ∃ d : L.disc i ⟶ (H₀).X, L.incl i ≫ d = a.val i at ha
  change ∀ᶠ i in cofinite, ∃ d : L.disc i ⟶ (H₀).X, L.incl i ≫ d = C.loops G a.val i
  filter_upwards [ha] with i hi
  obtain ⟨d,hd⟩ := hi
  exact ⟨_,(scalar_comp G (C.disc i) (C.puncture i) _ (C.incl i) d).trans
    (congrArg (scalar G (C.puncture i)) hd)⟩

/-- The induced endomorphism of restricted transitions. -/
def adeles : L.adelic H₀ →* L.adelic H₀ :=
  ((C.loops G).comp (L.adelic H₀).subtype).codRestrict _ (C.loops_mem G)

variable {G}

theorem realizes {a : L.adelic H₀} (h : Realizes a.val F) :
    Realizes (C.adeles G a).val ((reindex G f).obj F) := by
  obtain ⟨p,q,hq⟩ := h
  refine ⟨sectionMap C.generic F p,fun i => sectionMap (C.disc i) F (q i),fun i => ?_⟩
  change scalar G (C.puncture i) (a.val i) • _ = _
  rw [sectionMap_comp _ _ F _ (C.incl i),sectionMap_comp _ _ F _ (C.field i),
    sectionMap_smul,hq]

end Change
end Langlands.Endoscopy.Weighted.FrameDiagram
