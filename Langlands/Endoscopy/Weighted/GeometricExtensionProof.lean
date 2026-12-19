import Langlands.Endoscopy.Weighted.GeometricExtension
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullbackProof
import Langlands.Endoscopy.Weighted.EquisingularComparisonProof
import Langlands.Endoscopy.Weighted.RegularComparisonProof
import Langlands.Endoscopy.Weighted.WeightedShiftProof
import Langlands.Endoscopy.Weighted.LogGermRigidityProof

/-! # Proof of the passage from the regular sums to the geometric orbital dual -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r s

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The transpose of test transfer takes the stable geometric sum into the
ordinary geometric sum, class by class. -/
theorem GermSupports.map_le {P : RegularData.{u,v,w,t} F} (L : GermSupports.{u,v,w,t,s} P) :
    (geometric P.B L.stable).map P.T.dualMap ≤ geometric P.A L.source := by
  obtain ⟨-, -, htg⟩ := orbitalGerm.{u,v}
  unfold geometric
  rw [Submodule.map_iSup]
  refine iSup_le fun c => ?_
  have := L.source_finite c
  exact (htg P.A P.B P.h P.T P.transfer (L.source c) (L.stable c) (L.nearby c)
    (L.detects c)).1.trans (le_iSup (fun c => geometricAt P.A (L.source c)) c)

/-- Equality of the two forms on the equisingular sum, given the regular identity. -/
theorem GermSupports.eq_of_regular {P : RegularData.{u,v,w,t} F}
    (L : GermSupports.{u,v,w,t,s} P) (hc : RegularComparisonStatement.{u,v,w})
    (hreg : ∀ j : P.h.regular,
      P.endoscopic (P.B.eval j.val) = P.transferred (P.B.eval j.val)) :
    ∀ δ ∈ L.equisingular, P.endoscopic δ = P.transferred δ := by
  intro δ hδ
  refine Submodule.iSup_induction
    (fun c : {c // L.equi c} => geometricAt P.B (L.stable c.val))
    (motive := fun δ => P.endoscopic δ = P.transferred δ) hδ ?_ ?_ ?_
  · intro c τ hτ
    have := L.source_finite c.val
    have := L.stable_finite c.val c.prop
    obtain ⟨H, hH, hv⟩ := L.local_germs c.val c.prop
    exact (hc P.A P.B P.R P.E P.D.inducedElliptic P.root P.D.coefficient P.h P.T P.transfer
      hreg (L.source c.val) (L.stable c.val) (L.nearby c.val) (L.detects c.val) H hH τ hτ).2 hv
  · simp
  · intro x y hx hy
    simp [map_add, hx, hy]

/-- The two expansions for one stable geometric distribution. -/
theorem Deformations.expansions [CharZero F] {P : RegularData.{u,v,w,t} F}
    {L : GermSupports.{u,v,w,t,s} P} (U : Deformations L)
    (hs : WeightedShiftStatement.{u,v,w,t}) (δ : Dist P.B)
    (hδ : δ ∈ geometric P.B L.stable) : U.Expansions δ := by
  obtain ⟨ho, hst⟩ := hs
  obtain ⟨-, -, hd, hd', -, -, hpull⟩ := twistPullback.{t} F U.I U.J U.S U.S' U.D U.roots
  refine ⟨?_, ?_⟩
  · have h := (hst F U.J U.S' coordinateRadius hd' P.B P.E U.shift' δ
      (U.auxiliary δ hδ)).2.2 P.D.inducedElliptic P.root P.D.coefficient
    exact (hpull _ _ h).1
  · have hmem : P.T.dualMap δ ∈ U.W.space := U.covers (L.map_le ⟨δ, hδ, rfl⟩)
    exact (ho F U.I U.S coordinateRadius hd P.A P.R U.W U.shift U.ordinary).2 _ hmem

/-- General position equality and the unshifted equality, given the regular
identity for the datum. -/
theorem Deformations.identity [CharZero F] {P : RegularData.{u,v,w,t} F}
    {L : GermSupports.{u,v,w,t,s} P} (U : Deformations L)
    (hc : RegularComparisonStatement.{u,v,w}) (hs : WeightedShiftStatement.{u,v,w,t})
    (hr : LogGermRigidityStatement.{t})
    (hreg : ∀ j : P.h.regular,
      P.endoscopic (P.B.eval j.val) = P.transferred (P.B.eval j.val))
    (δ : Dist P.B) (hδ : δ ∈ geometric P.B L.stable) :
    GenericEq U.S (U.left δ) (U.right δ) ∧ P.endoscopic δ = P.transferred δ := by
  have hgen : GenericEq U.S (U.left δ) (U.right δ) := by
    filter_upwards [U.generic δ hδ] with a ha hroot
    obtain ⟨hequi, hcomm⟩ := ha hroot
    simp only [Deformations.left, Deformations.right]
    rw [L.eq_of_regular hc hreg _ hequi, ← hcomm]
    rfl
  refine ⟨hgen, ?_⟩
  obtain ⟨hrad, -, hsep⟩ := hr
  obtain ⟨-, -, hd, hd', -, -, hpull⟩ := twistPullback.{t} F U.I U.J U.S U.S' U.D U.roots
  have hex := (hs.2 F U.J U.S' coordinateRadius hd' P.B P.E U.shift' δ
    (U.auxiliary δ hδ)).2.2 P.D.inducedElliptic P.root P.D.coefficient
  have huniq : UniqueModuloError U.S (coordinateRadius (F := F)) :=
    (hrad F U.I).2 U.S coordinateRadius (hrad F U.I).1
      ⟨1, one_pos, Eventually.of_forall fun a => by simp⟩
  have hsepS : SeparatesConstants F U.S := hsep F U.I U.S U.roots.1 U.small
  exact (hpull _ _ hex).2 _ _ (U.expansions hs δ hδ).2 hgen huniq hsepS

/-- The passage to the geometric orbital dual, from the regular bridge, the
comparison on regular lifts, the central shift expansions and logarithmic rigidity. -/
theorem geometricExtension_of (hb : RegularBridgeStatement.{u,v,w,t,r})
    (hc : RegularComparisonStatement.{u,v,w}) (hs : WeightedShiftStatement.{u,v,w,t})
    (hr : LogGermRigidityStatement.{t}) :
    GeometricExtensionStatement.{u,v,w,t,r,s} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ _ _ _ ι p hp i L
    exact ⟨L.map_le, L.eq_of_regular hc ((hb F ι p).2 hp i)⟩
  · intro F _ _ _ _ _ P L U δ hδ
    exact U.expansions hs δ hδ
  · intro F _ _ _ _ _ ι p hp i L U δ hδ
    exact U.identity hc hs hr ((hb F ι p).2 hp i) δ hδ

/-- MW II.4.5–8: the weighted identity extends from the regular sums to the
geometric orbital dual. -/
theorem geometricExtension : GeometricExtensionStatement.{u,v,w,t,r,s} :=
  geometricExtension_of regularBridge regularComparison weightedShift logGermRigidity

end Langlands.Endoscopy.Weighted.Unramified
