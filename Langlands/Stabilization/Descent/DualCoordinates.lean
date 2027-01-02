import Langlands.Stabilization.Descent.DescentEdges
import Langlands.Stabilization.TwistedElliptic.MarkedChains

/-! # The descent parameters in cocharacter coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent.DescentChart

open Endoscopy.Data Endoscopy.Parameter TwistedElliptic TwistedElliptic.TorusDual

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {F : Type} [Field F] {B C : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Identifications of the dual tori with characters of cocharacters,
respecting the action, differential and topology on the cochain term. -/
structure DualCoordinates (R : DescentChart L) (p : W →* Gal(AlgebraicClosure F/F))
    (g : B.toGrp ⟶ C.toGrp) where
  a : R.A ≃* Points C
  b : R.B ≃* Points B
  act₀ : ∀ w t, a (R.C.act₀ w t) = TorusDual.action C (p w) (a t)
  act₁ : ∀ w s, b (R.C.act₁ w s) = TorusDual.action B (p w) (b s)
  differential : ∀ t, b (R.C.d t) = pull g (a t)
  regular : ∀ u : W → R.A, Continuous u ↔ ∀ m, Continuous fun w => a (u w) m

namespace DualCoordinates

variable {R : DescentChart L} {p : W →* Gal(AlgebraicClosure F/F)}
    {g : B.toGrp ⟶ C.toGrp} (e : R.DualCoordinates p g)

/-- Forget the two pointwise lifts and express both entries in lattice coordinates. -/
def pair : ((W → R.T) × R.T) →* ((W → Points C) × Points B) where
  toFun x := (fun w => e.a (R.q (x.1 w)), e.b (R.p x.2))
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

theorem pair_surjective : Function.Surjective e.pair := by
  rintro ⟨a,b⟩
  choose u hu using fun w => e.a.surjective.comp R.ontoQ (a w)
  obtain ⟨s,hs⟩ := e.b.surjective.comp R.ontoP b
  exact ⟨(u,s), Prod.ext (funext hu) hs⟩

variable [IsTopologicalGroup R.A]

theorem cycle_iff (x : (W → R.T) × R.T) : e.pair x ∈ cycles p g ↔ x ∈ R.liftedCycles := by
  change (weilComplex p g).IsCycle (e.pair x) ↔ R.C.IsCycle (R.project x)
  unfold Endoscopy.Principal.TorusComplex.IsCycle
  rw [R.continuous, e.regular]
  apply and_congr Iff.rfl
  apply and_congr
  · refine forall_congr' fun w => forall_congr' fun v => ?_
    change e.a (R.q (x.1 (w*v))) = e.a (R.q (x.1 w)) * TorusDual.action C (p w) (e.a (R.q (x.1 v))) ↔
      R.q (x.1 (w*v)) = R.q (x.1 w) * R.C.act₀ w (R.q (x.1 v))
    rw [← e.act₀, ← map_mul, e.a.injective.eq_iff]
  · refine forall_congr' fun w => ?_
    change pull g (e.a (R.q (x.1 w))) =
      (e.b (R.p x.2))⁻¹ * TorusDual.action B (p w) (e.b (R.p x.2)) ↔
      R.C.d (R.q (x.1 w)) = (R.p x.2)⁻¹ * R.C.act₁ w (R.p x.2)
    conv_rhs => rw [← e.b.injective.eq_iff, map_mul, map_inv, e.differential, e.act₁]

/-- The cycle in the dual of `B → C` represented by a lifted cycle. -/
def cycle : R.liftedCycles →* cycles p g :=
  (e.pair.comp R.liftedCycles.subtype).codRestrict _ fun x => (e.cycle_iff x).mpr x.property

theorem cycle_surjective : Function.Surjective e.cycle := by
  intro y
  obtain ⟨x,hx⟩ := e.pair_surjective y.val
  exact ⟨⟨x,(e.cycle_iff x).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩

theorem boundary_iff (x : R.liftedCycles) (t : R.A) :
    (e.cycle x).val = (weilComplex p g).boundary (e.a t) ↔ R.change t = R.project x.val := by
  rw [Prod.ext_iff, Prod.ext_iff, funext_iff, funext_iff]
  apply and_congr
  · refine forall_congr' fun w => ?_
    change e.a (R.q (x.val.1 w)) = (e.a t)⁻¹ * TorusDual.action C (p w) (e.a t) ↔
      t⁻¹ * R.C.act₀ w t = R.q (x.val.1 w)
    conv_rhs => rw [eq_comm, ← e.a.injective.eq_iff, map_mul, map_inv, e.act₀]
  · change e.b (R.p x.val.2) = pull g (e.a t) ↔ R.C.d t = R.p x.val.2
    rw [← e.differential, e.b.injective.eq_iff, eq_comm]

theorem kernel : ((classOf p g).comp e.cycle).ker = R.liftedBoundaries := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, classOf_eq_one]
  change _ ↔ ∃ t, R.change t = R.project x.val
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,rfl⟩ := e.a.surjective u
    exact ⟨t,(e.boundary_iff x t).mp hu⟩
  · rintro ⟨t,ht⟩
    exact ⟨e.a t,(e.boundary_iff x t).mpr ht⟩

/-- The identification with continuous two-term Weil hypercohomology. -/
def cohomology : R.Parameters ≃* H1 p g :=
  MulEquiv.ofBijective (QuotientGroup.lift _ ((classOf p g).comp e.cycle) e.kernel.ge)
    ⟨(QuotientGroup.injective_lift_iff _ _ _).mpr e.kernel.symm, by
      intro z
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (boundaries p g) z
      obtain ⟨x,rfl⟩ := e.cycle_surjective a
      exact ⟨R.parameter x,rfl⟩⟩

theorem cohomology_parameter (x : R.liftedCycles) :
    e.cohomology (R.parameter x) = classOf p g (e.cycle x) := rfl

/-- The resulting faithful evaluation on total cycles of the Weil bar complex. -/
def evaluate : R.Parameters →* (ChainCycles p g →* ℂˣ) :=
  (pairing p g).comp e.cohomology.toMonoidHom

theorem evaluate_injective : Function.Injective e.evaluate :=
  (pairing_injective p g).comp e.cohomology.injective

theorem evaluate_parameter (x : R.liftedCycles) (z : ChainCycles p g) :
    e.evaluate (R.parameter x) z = WeilChain.evaluate
      (fun w => e.a (R.q (x.val.1 w))) (e.b (R.p x.val.2)) z.val := rfl

end DualCoordinates
end Langlands.Stabilization.Descent.DescentChart
