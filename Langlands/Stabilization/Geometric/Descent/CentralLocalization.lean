import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Rational.PolynomialNormCentral
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Langlands.Stabilization.Geometric.Descent.FibreRepresentatives

/-! # Detecting central classes by localization -/

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

section Field

open GaloisPointComparison

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C : Component F} {D : Component K}

/-- Centrality is detected by one component localization. -/
theorem central_onPoints_iff (l : ComponentLocalization C D) (x : C.points) :
    CentralSection (l.onPoints x) ↔ CentralSection x := by
  let b := algebraBaseMap F K
  let a : (Over.map b).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _) := Over.homMk b (by simp)
  have ha : baseChangePointsEquiv b C.G (Over.mk (𝟙 _)) (rationalExtend F K C.G x) = a ≫ x := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    exact rationalExtend_fst F K C.G x
  have : Flat a.left := (fieldExtension_fpqc F K).2.1
  have : Surjective a.left := (fieldExtension_fpqc F K).1
  refine (mem_center_comp_iso_iff l.iso (rationalExtend F K C.G x)).trans ?_
  rw [center_baseChange, SubgroupFunctor.mem_baseChange, ha]
  exact ⟨mem_center_of_flat_surjective a, (GroupScheme.center C.G).comp_mem a⟩

/-- Centrality of a global rational semisimple conjugacy class. -/
def RationalSS.Central (c : RationalSS C) : Prop := CentralSection c.rep

theorem RationalSS.central_iff {c : RationalSS C} {x : C.points} (hx : ConjClasses.mk x = c.val) :
    c.Central ↔ CentralSection x := by
  have h := ConjClasses.mk_eq_mk_iff_isConj.mp (c.mk_rep.trans hx.symm)
  exact ⟨fun hc => CentralSection.of_isConj hc h, fun hc => hc.of_isConj h.symm⟩

end Field

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {c : χ.SS S} {K : ∀ i, Levels (G.component i).G} {d : RationalFibre q c}

/-- For an empty set of places the local centrality test is vacuous. -/
theorem central_localize_iff (Q : GlobalKGroup F) (S : Finset (Place F))
    (a : RationalClasses Q.toMultipleGroup) :
    (localize Q S a).Central ↔ (S.Nonempty → a.2.Central) := by
  unfold localize localizeClass
  rw [← a.2.mk_rep]
  change LocalComponentClasses.Central (Q := Q) (S := S)
    ⟨Q.indices S a.1, ConjClasses.mk (Q.rationalAt S a.1 a.2.rep)⟩ ↔ _
  rw [LocalComponentClasses.central_mk_iff]
  constructor
  · rintro h ⟨v, hv⟩
    exact (central_onPoints_iff ((Q.localization v).component a.1) a.2.rep).mp (h ⟨v, hv⟩)
  · intro h v
    exact (central_onPoints_iff ((Q.localization v.val).component a.1) a.2.rep).mpr
      (h ⟨v.val, v.property⟩)

theorem RationalFibre.BoundedRep.central_iff (p : RationalFibre.BoundedRep K d) :
    (quotientClass q c).Central ↔ (S.Nonempty → CentralSection (rationalPoints.map (q.map p.i) p.s)) := by
  rw [← d.property, central_localize_iff, p.represents]
  exact imp_congr_right fun _ => RationalSS.central_iff rfl

end Langlands.Stabilization.Geometric.Descent
