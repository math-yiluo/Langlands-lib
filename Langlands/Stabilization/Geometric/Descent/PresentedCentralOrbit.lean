import Langlands.Stabilization.Geometric.Descent.OrbitSelection
import Langlands.Stabilization.Geometric.Descent.RationalAtCentre

/-! # The rational formula from one central presentation -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.InvariantTerm.CentralPresentation

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {e : D.Γ}
    {M : CoefficientSystem.{0,0,0,0} F} {b : ∀ i, M.Lower i}
    {R : CentralTransfers M} {C : CoefficientFamilies.{0,0,0,0} D}
    {Y : InvariantTerm.{0,0,0,0} D e} (P : CentralPresentation R b C Y)

/-- The shift itself gives a bounded rational origin, including the localization. -/
def origin : CentralOrigin q (D.semisimple e) := by
  have hs : (G.component Y.i).Semisimple (P.shift.centre.onPoints Y.i P.shift.z.val) :=
    P.point.symm ▸ Y.semisimple
  refine ⟨P.shift.centre, P.shift.z, Y.i, hs, ?_⟩
  refine Eq.trans (congrArg (localize Q S) ?_) Y.fibre.property
  apply congrArg (Sigma.mk (q.index Y.i))
  apply Subtype.ext
  change ConjClasses.mk (rationalPoints.map (q.map Y.i)
    (P.shift.centre.onPoints Y.i P.shift.z.val)) = ConjClasses.mk Y.image
  rw [P.point]
  rfl

include P in
theorem central : CentralΓ q D e := by
  change (quotientClass q (D.semisimple e)).Central
  rw [← P.origin.fibre.property, central_localize_iff]
  intro _
  exact (RationalSS.central_iff (c := P.origin.fibre.val.2) (x :=
    rationalPoints.map (q.map P.origin.i) (P.origin.centre.onPoints P.origin.i P.origin.z.val))
    rfl).mpr ((q.toCentralExtension.componentQuotient _).central_map P.origin.central)

include P in
theorem weight_one {K : ∀ i, Levels (G.component i).G}
    (hK : ∀ i, HyperspecialOutside S (K i))
    (r : ∀ d : RationalFibre q (D.semisimple e), (Q.component d.val.1).points)
    (hr : ∀ d, ConjClasses.mk (r d) = d.val.2.val)
    (d : RationalFibre q (D.semisimple e)) :
    fibreWeight q (D.semisimple e) (q.imageLevels K) r d = 1 := by
  let := RationalFibre.subsingleton_of_central T.arch P.central
  rw [RationalFibre.fibreWeight_eq r hr, Subsingleton.elim d P.origin.fibre]
  have hw := (P.origin.representative T.arch hK).weight_ne_zero rationalComponentRatio
  exact ite_eq_left ((invariantWeight_ne_zero_iff _ S _ _).mp hw)

/-- In the quasi-split case require transport of the invariant form between
the two presentations on admissible tests. -/
def InvariantTransport : Prop :=
  G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ Y.U.adm,
    (P.transport.left b).invariantForm elliptic f =
    (P.transport.right b).invariantForm elliptic (P.transport.basis.test f)

theorem coordinate (hb : M.IsSolution b) (hI : R.InvariantForms b)
    (ht : P.InvariantTransport) (ha : D.admissibleΓ e) :
    C.aEndEll e = Y.C.aEndEll Y.coordinate.val := by
  by_cases hg : G.toMultipleGroup.IsQuasiSplit
  · have hcov : (P.transport.right b).aEndEll e =
        (P.transport.right b).aEndEll (P.shift.basis.invariant e) :=
      CentralTransfers.endoscopic P.transport.inputs hb hI P.member e ha
    rw [P.right, P.left, hcov, ← P.coordinate_eq]
    have hu := Y.D.ΓunipAt_subset _ Y.coordinate.property
    have had := Y.D.admissibleΓ_of_identity _ ((Y.D.mem_Γunip_iff_part _).mp hu)
    exact (P.transport.endoscopic hb (ht hg) _ had).symm
  · exact P.nonquasi hb hI hg ha

theorem orbit (hb : M.IsSolution b) (hI : R.InvariantForms b)
    (ht : P.InvariantTransport) (ha : D.admissibleΓ e) {z : ℂ} (hz : Y.OrbitValue z) :
    C.aEndEll e = z := by
  rw [(Y.orbitValue_iff _).mp hz, Y.endoscopicValue_of_connected
    ((Y.central_image P.central).connected _) Y.coordinate Y.jordan]
  exact P.coordinate hb hI ht ha

/-- A single presentation suffices for (2.8) on this label, at any
hyperspecial outside levels. -/
theorem descent (hb : M.IsSolution b) (hI : R.InvariantForms b)
    (ht : P.InvariantTransport) (ha : D.admissibleΓ e)
    {K : ∀ i, Levels (G.component i).G} (hK : ∀ i, HyperspecialOutside S (K i))
    (g : RationalFibre q (D.semisimple e) → ℂ) (hg : Y.OrbitValue (g Y.fibre)) :
    HasRationalSum K (D.semisimple e) g (C.aEndEll e) := by
  intro r hr
  let := RationalFibre.subsingleton_of_central T.arch P.central
  refine ⟨Set.toFinite _, ?_⟩
  rw [rationalDescentSum, finsum_eq_single _ Y.fibre (fun d hd =>
    (hd (Subsingleton.elim d Y.fibre)).elim), P.weight_one hK r hr, one_mul]
  exact P.orbit hb hI ht ha hg

end Langlands.Stabilization.Geometric.Descent.InvariantTerm.CentralPresentation
