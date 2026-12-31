import Langlands.Stabilization.Geometric.Descent.EllipticTorusImage
import Langlands.Stabilization.Geometric.Descent.StableLocalization
import Langlands.Stabilization.Geometric.RegularProjectionFibre
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Full centralizers under geometric conjugacy across components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.SemiCartesianMonoidalCategory
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric
open Descent

namespace Frame
section
variable {S S' : Scheme.{u}} {G H : GroupScheme S} {b : S' ⟶ S}
    (e : LocalGroupIso G H (Over.mk b))

theorem frame_point (x : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj G).X) :
    baseChangeBasePointsEquiv b H (x ≫ e.toBaseChangeIso.hom.hom.hom) =
      e.toFun (𝟙 _) (baseChangeBasePointsEquiv b G x) := by
  let a : Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 S')) := Over.isoMk (Iso.refl S') (by simp)
  let z := LocalGroupIso.baseChangeTestPoint (U := Over.mk b) (Over.mk (𝟙 S'))
  have ha : a.hom ≫ z = 𝟙 _ := by ext; simp [a,z,LocalGroupIso.baseChangeTestPoint]
  change a.hom ≫ baseChangePointsEquiv b H _ (x ≫ e.toBaseChangeIso.hom.hom.hom) =
    e.toFun (𝟙 _) (a.hom ≫ baseChangePointsEquiv b G _ x)
  exact (congrArg (a.hom ≫ ·) (e.toBaseChangeIso_hom_points _ x)).trans
    ((e.naturality a.hom z (baseChangePointsEquiv b G _ x)).symm.trans
      (by rw [ha]))

/-- Adjust the frame by a geometric conjugator. -/
def adjusted (g : Over.mk b ⟶ H.X) :
    (GroupScheme.baseChange b).obj G ≅ (GroupScheme.baseChange b).obj H :=
  e.toBaseChangeIso ≪≫ ((GroupScheme.baseChange b).obj H).innerIso
    ((baseChangeBasePointsEquiv b H).symm g)

theorem adjusted_point (x : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj G).X)
    (g : Over.mk b ⟶ H.X) :
    baseChangeBasePointsEquiv b H (x ≫ (adjusted e g).hom.hom.hom) =
      g * e.toFun (𝟙 _) (baseChangeBasePointsEquiv b G x) * g⁻¹ := by
  have hc (p : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X) :
      ((GroupScheme.baseChange b).obj H).constantPoint p (Over.mk (𝟙 S')) = p := by
    exact Category.id_comp _
  rw [adjusted,Iso.trans_hom,Grp.comp_hom_hom,← Category.assoc]
  erw [comp_innerIso_hom ((GroupScheme.baseChange b).obj H) _ _ (x ≫ e.toBaseChangeIso.hom.hom.hom),hc,
    map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,frame_point]

end

variable {k : Type u} [Field k] [CharZero k] {A B : Component k}
    {x : A.points} {y : B.points} (e : LocalGroupIso A.G B.G (barSpec k))
    (h : IsConj (toUnit (barSpec k) ≫ y) (e.toFun (𝟙 _) (toUnit (barSpec k) ≫ x)))

include h in
theorem centralizer_transport :
    Nonempty ((GroupScheme.baseChange (barSpec k).hom).obj (fullCentralizer A.reductive x).group ≅
      (GroupScheme.baseChange (barSpec k).hom).obj (fullCentralizer B.reductive y).group) := by
  let b := (barSpec k).hom
  have hA := (fullCentralizer A.reductive x).represents.baseChange b
  have hB := (fullCentralizer B.reductive y).represents.baseChange b
  rw [pointCentralizer_baseChange] at hA hB
  obtain ⟨g,hg⟩ := isConj_iff.mp h.symm
  have he := isRepresentedBy_pointCentralizer_comp_iso hA (adjusted e g)
  have hx : (baseChangeBasePointsEquiv b A.G).symm (toUnit (Over.mk b) ≫ x) ≫
      (adjusted e g).hom.hom.hom = (baseChangeBasePointsEquiv b B.G).symm (toUnit (Over.mk b) ≫ y) := by
    apply (baseChangeBasePointsEquiv b B.G).injective
    rw [adjusted_point,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact hg
  rw [hx] at he
  exact ⟨he.isoOfIsRepresentedBy hB⟩

include h in
theorem centralizer_torus (hx : IsTorus (fullCentralizer A.reductive x).group) :
    IsTorus (fullCentralizer B.reductive y).group := by
  obtain ⟨i⟩ := centralizer_transport e h
  apply IsTorus.of_baseChange (K := AlgebraicClosure k)
  exact IsTorus.of_iso i.symm (hx.baseChange (K := AlgebraicClosure k))

end Frame

variable {k : Type u} [Field k] [CharZero k] {A : Component k}

theorem Component.stronglyRegular_of_toral {x : A.points}
    (hx : IsTorus (fullCentralizer A.reductive x).group) : A.StronglyRegular x := by
  refine ⟨?_,hx⟩
  let C := fullCentralizer A.reductive x
  let T : CommGroupScheme (Spec (CommRingCat.of k)) := { C.group with comm := hx.isCommMonObj }
  have hm : x ∈ (SubgroupFunctor.range C.hom).carrier (Over.mk (𝟙 _)) := by
    rw [C.represents.2,mem_pointCentralizer]
    have he : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ := toUnit_unique _ _
    rw [he,Category.id_comp]
  obtain ⟨t,ht⟩ := hm
  exact ht ▸ semisimple_torus_image (C := A) (T := T) hx C.hom t

variable {M : MultipleGroup k} {i j : M.Index} {x : (M.component i).points} {y : (M.component j).points}

theorem MultipleGroup.GeometricallyConjugate.stronglyRegular
    (h : M.GeometricallyConjugate (i := i) (j := j) x y) (hy : (M.component j).StronglyRegular y) :
    (M.component i).StronglyRegular x := by
  let f := M.isClass.choose
  exact Component.stronglyRegular_of_toral
    (Frame.centralizer_torus (f.ψ i j) (h f M.isClass.choose_spec.1) hy.2)

variable (C : CentralTorus M)

theorem CentralTorus.stronglyRegular_translate (z : rationalPoints C.Z.toGrp)
    (hx : (M.component i).StronglyRegular x) :
    (M.component i).StronglyRegular (rationalPoints.map (C.embed i) z * x) := by
  apply Component.stronglyRegular_of_toral
  let A := fullCentralizer (M.component i).reductive (rationalPoints.map (C.embed i) z * x)
  let B := fullCentralizer (M.component i).reductive x
  have he : SubgroupFunctor.range A.hom = SubgroupFunctor.range B.hom := by
    rw [A.represents.2,B.represents.2]
    ext T g
    rw [mem_pointCentralizer,mem_pointCentralizer,MonObj.comp_mul]
    have hc : Commute (toUnit T ≫ rationalPoints.map (C.embed i) z) g := by
      rw [rationalPoints.map_apply,← Category.assoc]
      exact commute_of_mem_center (C.central i T _) g
    rw [← mul_assoc,← hc.eq,mul_assoc,mul_assoc,mul_right_inj]
  exact IsTorus.of_iso (A.closed.sourceIsoOfRangeEq B.closed he) hx.2

/-- No geometric point of the central torus except the identity preserves the
geometric class of this lift. -/
def CentralTorus.freeLift (i : M.Index) (x : (M.component i).points) : Prop :=
  ∀ t : barSpec k ⟶ C.Z.toGrp.X, IsConj (toUnit (barSpec k) ≫ x)
    ((t ≫ (C.embed i).hom.hom) * (toUnit (barSpec k) ≫ x)) → t = 1

theorem CentralTorus.freeLift_translate (z : rationalPoints C.Z.toGrp) (hx : C.freeLift i x) :
    C.freeLift i (rationalPoints.map (C.embed i) z * x) := by
  intro t ht
  let a := toUnit (barSpec k)
  let u := a ≫ rationalPoints.map (C.embed i) z
  have hc (g : barSpec k ⟶ (M.component i).G.X) : Commute u g := by
    unfold u
    rw [rationalPoints.map_apply,← Category.assoc]
    exact commute_of_mem_center (C.central i _ _) g
  apply hx t
  rw [MonObj.comp_mul] at ht
  obtain ⟨g,hg⟩ := isConj_iff.mp ht
  change g * (u * (a ≫ x)) * g⁻¹ = (t ≫ (C.embed i).hom.hom) * (u * (a ≫ x)) at hg
  rw [← mul_assoc g u,← (hc g).eq,mul_assoc u g,mul_assoc u _ g⁻¹,← mul_assoc (t ≫ _) u,
    ← (hc _).eq,mul_assoc u (t ≫ _),mul_right_inj] at hg
  exact isConj_iff.mpr ⟨g,hg⟩

theorem CentralTorus.freeLift_conjugate (h : M.GeometricallyConjugate (i := i) (j := j) x y)
    (hx : C.freeLift i x) : C.freeLift j y := by
  intro t ht
  obtain ⟨f,hf,_⟩ := M.isClass
  let e := (f.ψ i j).toFun (𝟙 (barSpec k))
  let a := toUnit (barSpec k)
  have he : IsConj (a ≫ x) (e (a ≫ y)) := h f hf
  apply hx t
  have hm : IsConj (e (a ≫ y)) ((t ≫ (C.embed i).hom.hom) * e (a ≫ y)) := by
    obtain ⟨g,hg⟩ := isConj_iff.mp ht
    refine isConj_iff.mpr ⟨e g,?_⟩
    have ht' : e (t ≫ (C.embed j).hom.hom) = t ≫ (C.embed i).hom.hom := C.compatible f hf i j _ _
    rw [← map_inv,← map_mul,← map_mul,hg,map_mul,ht']
  refine (he.trans hm).trans ?_
  obtain ⟨g,hg⟩ := isConj_iff.mp he.symm
  refine isConj_iff.mpr ⟨g,?_⟩
  have ht' : Commute (t ≫ (C.embed i).hom.hom) g := commute_of_mem_center (C.central i _ _) _
  rw [← mul_assoc,← ht'.eq,mul_assoc (t ≫ _) g,mul_assoc (t ≫ _) _ g⁻¹,hg]

open Langlands.Global

theorem RegularOrbit.RegularAt.of_related {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {W : GlobalCentralTorus G} {V : Finset (Place F)} {w : V}
    {p q : (G.localGroup w.val).toMultipleGroup.points}
    (hp : RegularOrbit.RegularAt W w p) (h : RegularOrbit.RelatedAt W w q p) :
    RegularOrbit.RegularAt W w q := by
  obtain ⟨z,hz⟩ := h
  let Z := W.localTorus w.val
  exact ⟨hz.stronglyRegular (Z.stronglyRegular_translate z hp.1),
    Z.freeLift_conjugate hz.symm (Z.freeLift_translate z hp.2)⟩

end Langlands.Stabilization.Geometric
