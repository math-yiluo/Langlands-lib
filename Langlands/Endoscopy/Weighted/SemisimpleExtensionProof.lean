import Langlands.Endoscopy.Weighted.SemisimpleExtension
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.Weighted.ShiftTransportProof
import Langlands.Endoscopy.Weighted.ShiftCentralizerProof
import Langlands.Endoscopy.Weighted.GeometricExtensionProof

/-! # From semisimple class shifts to the weighted identity on local duals -/

noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r s l

section Restriction

variable {A B : Tests.{u,v}} {ambient levi : Matching A B}

/-- The support condition on matching rows passes to a restricted family with
the same coefficients. -/
theorem RestrictsRows.matchedInvariants (h : RestrictsRows ambient levi) {C : Type*} {Y : Type*}
    {p : A.Index → Y} {q : B.Index → C} {d : C → Y} (hm : MatchedInvariants levi p q d) :
    MatchedInvariants ambient p q d := by
  intro j i hi
  obtain ⟨hj, hc⟩ := h j
  rw [hc] at hi
  exact hm ⟨j.val, hj⟩ i hi

/-- Density passes from the restricted regular locus to the larger one. -/
theorem RestrictsRows.dense [TopologicalSpace B.Index] (h : RestrictsRows ambient levi)
    (hd : Dense ambient.regular) : Dense levi.regular :=
  hd.mono fun j hj => (h ⟨j, hj⟩).1

end Restriction

/-- Row control and detection on the ambient regular locus, and the geometric
shifts on the Levi regular locus, from the transport of shifts and the
centralizer step. -/
theorem classTransport_of_shiftTransport (hT : ShiftTransportStatement.{u,v,s,s,t,l})
    (hC : ShiftCentralizerStatement.{t,l,s}) : ClassTransportStatement.{u,v,w,t,s,l} := by
  intro F _ _ _ _ _ P H U
  let _ := H.topIndex
  have hm : MatchedInvariants P.h H.p H.q H.d := H.restricts.matchedInvariants H.matched
  refine ⟨fun c => ⟨rowsNear_of_invariants hm H.d_cont c,
    detects_of_invariants denseDetection P.h H.q_cont H.eval_cont H.dense c⟩, ?_⟩
  exact (hT denseDetection hC P.A P.B H.levi P.T H.transfer (H.restricts.dense H.dense)
    H.eval_cont H.C H.Y H.p H.q H.d H.q_cont H.d_cont H.matched F U.I U.J U.S U.D U.a U.b U.σ U.χ
    U.locally_constant U.rows U.continuous U.classes H.K H.emb H.G H.M H.closed H.y U.z
    U.weights U.representatives).2

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : RegularData.{u,v,w,t} F}

/-- The germ supports given by the semisimple class maps. -/
def ClassData.germSupports (H : ClassData.{u,v,w,t,s,l} P) (hE : H.LocalExpansions)
    (hR : ∀ c, RowsNear P.h (H.ordinaryFilter c) (H.stableFilter c) ∧
      Detects P.B (H.stableFilter c) P.h.regular) : GermSupports.{u,v,w,t,s} P where
  C := H.C
  source := H.ordinaryFilter
  stable := H.stableFilter
  equi := H.equi
  source_finite := hE.1
  stable_finite c hc := (hE.2 c hc).1
  nearby c := (hR c).1
  detects c := (hR c).2
  local_germs c hc := (hE.2 c hc).2

/-- The deformations given by the transposes of the orbital translations. -/
def ClassShifts.deformations {H : ClassData.{u,v,w,t,s,l} P} (U : ClassShifts H)
    (hE : H.LocalExpansions)
    (hR : ∀ c, RowsNear P.h (H.ordinaryFilter c) (H.stableFilter c) ∧
      Detects P.B (H.stableFilter c) P.h.regular)
    (hG : GeometricShifts U.S U.D P.T H.stableFilter H.equi
      (fun x => (U.a x).onDist) (fun x => (U.b x).onDist)) :
    Deformations (H.germSupports hE hR) where
  I := U.I
  J := U.J
  S := U.S
  S' := U.S'
  D := U.D
  roots := U.roots
  small := U.small
  shift x := (U.a x).onDist
  shift' x := (U.b x).onDist
  W := U.W
  ordinary := U.ordinary
  covers := U.covers
  auxiliary := U.auxiliary
  generic _ hδ := hG.eventually hδ

/-- The weighted identity on the sum of the stable local duals from the
geometric extension. -/
theorem semisimpleIdentity_of_geometricExtension (hCT : ClassTransportStatement.{u,v,w,t,s,l})
    (hG : GeometricExtensionStatement.{u,v,w,t,r,s}) :
    SemisimpleIdentityStatement.{u,v,w,t,r,s,l} := by
  intro F _ _ _ _ _ ι p hp i H hE U δ hδ
  obtain ⟨hR, hS⟩ := hCT F (p i) H U
  exact (hG.2.2 F ι p hp i (H.germSupports hE hR) (U.deformations hE hR hS) δ hδ).2

/-- The semisimple extension from the three preceding statements. -/
theorem semisimpleExtension_of (hT : ShiftTransportStatement.{u,v,s,s,t,l})
    (hC : ShiftCentralizerStatement.{t,l,s}) (hG : GeometricExtensionStatement.{u,v,w,t,r,s}) :
    SemisimpleExtensionStatement.{u,v,w,t,r,s,l} :=
  ⟨classTransport_of_shiftTransport hT hC,
    semisimpleIdentity_of_geometricExtension (classTransport_of_shiftTransport hT hC) hG⟩

/-- The semisimple extension of the weighted identity (MW II.4.5–8). -/
theorem semisimpleExtension : SemisimpleExtensionStatement.{u,v,w,t,r,s,l} :=
  semisimpleExtension_of shiftTransport shiftCentralizer geometricExtension

end Langlands.Endoscopy.Weighted.Unramified
