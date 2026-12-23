import Langlands.Endoscopy.SimultaneousTransfer.RowSeparation
import Langlands.Endoscopy.Weighted.DescendedTorusPairing

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality Principal Weighted
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "K" => AlgebraicClosure F

/-- A dual cycle on a pair of auxiliary complexes and a map of the
coefficient group into the degree-zero kernel on the Galois side. -/
structure DualChange (A : CommGroupScheme (Spec (CommRingCat.of F))) where
  U : Type u
  V : Type u
  U' : Type u
  V' : Type u
  [gu : CommGroup U]
  [gv : CommGroup V]
  [gu' : CommGroup U']
  [gv' : CommGroup V']
  X : TorusComplex (GaloisSide F) U V
  Y : TorusComplex (WeilSide F) U' V'
  P : TorusComplex.Pairing X Y
  j : KernelTorusMap (affinePoints A.toGrp (CommAlgCat.of F K)) X
  z : (WeilSide F → U') × V'
  cycle : Y.IsCycle z

attribute [instance] DualChange.gu DualChange.gv DualChange.gu' DualChange.gv'

namespace DualChange
variable {A : CommGroupScheme (Spec (CommRingCat.of F))} (D : DualChange A)

/-- Character obtained by restriction of the pairing against the changing dual cycle. -/
def character : TorusH1 F K A →* ℂˣ := D.j.character D.P D.cycle

/-- The geometric cycle projects to the old cycle and to the transporter
class. On the Weil side, multiplication by the pulled-back dual cycle
recovers the old cycle. All three comparisons allow boundaries. -/
def Relates (r b : PairingTerm F) (a : TorusH1 F K A) : Prop :=
  ∃ (p : r.X.Map b.X) (i : b.Y.Map r.Y) (q : r.X.Map D.X) (k : D.Y.Map r.Y),
    TorusComplex.Natural p i r.pairing b.pairing ∧ TorusComplex.Natural q k r.pairing D.P ∧
    (∃ u, p.push r.geometric = b.geometric * b.X.boundary u) ∧
    (∃ (c : TwistedConjugacy.Cocycle (GaloisSide F) (affinePoints A.toGrp (CommAlgCat.of F K)))
      (hc : IsLocallyConstant c.val), lcClass c hc = a ∧
      ∃ v, q.push r.geometric = D.j.push c * D.X.boundary v) ∧
    r.Y.IsCycle (r.dual * k.push D.z) ∧
    ∃ w, r.dual * k.push D.z = i.push b.dual * r.Y.boundary w

variable {D}

theorem Relates.delta {r b : PairingTerm F} {a : TorusH1 F K A} (h : D.Relates r b a) :
    r.deltaImp = D.character a * b.deltaImp := by
  obtain ⟨p, i, q, k, hi, hk, ⟨u, hu⟩, ⟨c, hc, rfl, v, hv⟩, hm, w, hw⟩ := h
  have hb := hi r.geometric b.dual r.geometric_cycle b.dual_cycle
  rw [hu, b.pairing.change_left _ _ _ b.geometric_cycle b.dual_cycle
    (hu ▸ p.cycle r.geometric_cycle)] at hb
  have hz := hk r.geometric D.z r.geometric_cycle D.cycle
  rw [hv, D.P.change_left _ _ _ (D.j.cycle c hc) D.cycle (hv ▸ q.cycle r.geometric_cycle),
    ← D.j.character_class D.P D.cycle c hc] at hz
  have hprod := r.pairing.mul_right _ _ _ r.geometric_cycle r.dual_cycle (k.cycle D.cycle) hm
  rw [hw, r.pairing.change_right _ _ _ r.geometric_cycle (i.cycle b.dual_cycle) (hw ▸ hm),
    hb, hz] at hprod
  unfold PairingTerm.deltaImp character
  rw [hprod, mul_inv, mul_left_comm, mul_inv_cancel, mul_one]

variable [CharZero F]

/-- A dual projection adjoint to the map on transporter cocycles, taking
the changing cycle to the specified fixed dual point. -/
def Projects (D : DualChange A) (hA : IsTorus A.toGrp) (s : fixedDual (torusAction F K A)) : Prop :=
  ∃ (a : torusActions (WeilSide F) (geometricDual F K A))
    (h : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K A))
    (q : D.V' →* geometricDual F K A) (he : ∀ σ v, q (D.Y.act₁ σ v) = a σ (q v))
    (hd : ∀ u, q (D.Y.d u) = 1),
    TorusComplex.Natural D.j.classMap
      (TorusComplex.projection (B' := geometricDual F K A) D.Y a q he hd)
      (tateClassPairing F K A hA a h) D.P ∧ s.val = q D.z.2

theorem Projects.tate {hA : IsTorus A.toGrp} {s : fixedDual (torusAction F K A)}
    (h : D.Projects hA s) : D.character = descendedTate F K A hA s := by
  obtain ⟨a, ha, q, he, hd, hn, hs⟩ := h
  exact descendedTate_restrict F K A hA D.j D.P a ha q he hd hn D.cycle s hs

end DualChange

namespace LocalFamily.RowAt
variable [CharZero F] {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))

/-- Root and cycle data for two rows, using a common dual change at all rational points. -/
def ChangesBy (r b : Z.RowAt p) (D : DualChange A) (f : H →* TorusH1 F K A) : Prop :=
  ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (a : (m).ClassKernel),
    (m).RepresentsClass q.val a →
    let h := (r.same b).symm ▸ hq
    r.roots q h = b.roots q hq ∧ D.Relates (r.cycle q h) (b.cycle q hq) (f a.val)

theorem ChangesBy.byCharacter {r b : Z.RowAt p} {D : DualChange A} {f : H →* TorusH1 F K A}
    (h : r.ChangesBy b D f) : r.ByCharacter b (D.character.comp f) := by
  intro q hq a ha
  exact ⟨(h q hq a ha).1, (h q hq a ha).2.delta⟩

end LocalFamily.RowAt

namespace LocalFamily.RowSet
variable [CharZero F] {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}
  (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)

/-- Realization of the changes from fixed dual points by adjoint maps
of the complexes in the relative factors. -/
def TateChanges : Prop :=
  ∀ s : fixedDual (torusAction F K E.T), ∀ b ∈ U.rows, ∃ r ∈ U.rows, ∃ D : DualChange E.T,
    D.Projects E.maximal.1 s ∧ r.ChangesBy b D (torusH1Map F K E.j)

variable {U E}

theorem TateChanges.torusShifts (h : U.TateChanges E) : U.TorusShifts E := by
  intro s b hb
  obtain ⟨r, hr, D, hD, hc⟩ := h s b hb
  refine ⟨r, hr, fun q hq a ha v hv => ?_⟩
  have he := hc.byCharacter q hq a ha
  rw [MonoidHom.comp_apply, hD.tate, (descendedTate_eq_iff F K E.T E.maximal.1 s _ v).mpr hv] at he
  exact he

end LocalFamily.RowSet
end Langlands.Endoscopy.SimultaneousTransfer
