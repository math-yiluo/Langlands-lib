import Langlands.Stabilization.Geometric.LocalNormGerms
import Langlands.Stabilization.Geometric.LocalTransferFormula
import Langlands.Stabilization.Geometric.LocalSourceRecursion

/-! # The elliptic supplementary formula from source rows at norms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter Topology
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {L : SourceLevi X M} {G : SourceCentre X}

namespace SourceCentre

open Local.HeightChart
attribute [local instance] twistedPointTotallyDisconnected

/-- Compact sets of source parameters admit representatives up to central
translation, meeting the class and height locus of each ambient regular point. -/
def RegularLifts (C : SourceCentre M) (D : SourceHeight M) (L : SourceLevi X M) : Prop :=
  CompactLifts C.Z (locus D L) (fun i => D.parameter.index i.val)

variable {C : SourceCentre M} {D : SourceHeight M}

theorem RegularLifts.compact_at_height (h : C.RegularLifts D L)
    {K : Set D.param.T} (hK : IsCompact K) (y : HeightImage M.α) :
    ∃ U : Set (rationalPoints M.G), IsCompact U ∧
      ∀ a ∈ D.parameter.index '' L.L.regular, a ∈ K → D.height a = y →
        a ∈ D.param.P.value '' U := by
  obtain ⟨V, hv, hV⟩ := h K hK
  let E := twistedHeight M.α
  let W := ⋃ b ∈ E.height '' V, (C.Z : Set (rationalPoints M.G)) ∩
    (fun x => E.linear (Additive.ofMul x)) ⁻¹' {y - b}
  have hw : IsCompact W :=
    (finite_height_image E hv).isCompact_biUnion fun _ _ => C.compact _
  refine ⟨W * V, hw.mul hv, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hk hy
  obtain ⟨_, hx, z, x, hVx, rfl⟩ := not_disjoint_iff.mp (hV ⟨p, hp⟩ hk)
  refine ⟨_, ⟨z.val, mem_iUnion₂.mpr ⟨E.height x, ⟨x, hVx, rfl⟩, z.property, ?_⟩, x, hVx,
    rfl⟩, hx.1⟩
  have he : E.height (z.val * x) = y := hx.2.trans ((D.factors p).trans hy)
  rw [height_mul_left] at he
  exact eq_sub_of_add_eq' he

theorem RegularLifts.occupied [WeaklyLocallyCompactSpace D.param.T]
    (h : C.RegularLifts D L) {a : D.param.T} (ha : a ∈ closure (D.parameter.index '' L.L.regular)) :
    (D.param.fibre a).Nonempty := by
  obtain ⟨K, hk, hK⟩ := exists_compact_mem_nhds a
  obtain ⟨U, hu, hU⟩ := h.compact_at_height hk (D.height a)
  have hc : a ∈ closure (D.param.P.value '' U) := by
    rw [mem_closure_iff_frequently] at ha ⊢
    exact (ha.and_eventually ((eventually_mem_set.mpr hK).and (D.loc.eventually_eq a))).mono
      fun b hb => hU b hb.1 hb.2.1 hb.2.2
  rw [(hu.image D.param.P.continuous).isClosed.closure_eq] at hc
  obtain ⟨x, _, rfl⟩ := hc
  exact D.occupied x

theorem RegularLifts.limits [CharZero k] [WeaklyLocallyCompactSpace D.param.T]
    (h : C.RegularLifts D L) {e : LocalWeightedDatum M (WeilAt k)}
    {H : AuxiliaryHeight e.Y B} (n : TransferParameters e D.param H.fibres) :
    n.OccupiedLimits L :=
  fun _ hc => h.occupied hc

end SourceCentre

theorem AuxiliaryHeight.GermsOn.mono {Y : StableSpace k} {H : AuxiliaryHeight Y B}
    {S : Submodule ℂ X.tests.Q} {I : Dist Y.tests →ₗ[ℂ] Dist X.tests}
    {J J' : Set (Regular Y.φ)} (g : H.GermsOn S I J) (sub : J' ⊆ J) :
    H.GermsOn S I J' := by
  intro f c
  obtain ⟨x, hx, hr⟩ := g f c
  exact ⟨x, hx, hr.mono fun _ hp h => hp (sub h)⟩

namespace SupplementaryDatum

variable [CharZero k] {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)
  {F : Type} [Field F] [NumberField F] {E : Setting F}
  {d : E.Datum} {v : FinitePlace F} {t : LocalTriplet X}
  {P : ComparisonDomain} {Q : GermPairDomain} {laws : DescentLaws.{0}}
  {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i)) {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  {Z : FullCentre (C.E.levi i).Y} (h : H.HeightComparison D)
  (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)
  {Ω : Set (Regular (C.E.levi i).Y.φ)}
  (m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 1000000 in
/-- The paired source comparisons suffice at every occupied source
parameter. The modification can use any separating set of regular points. -/
theorem elliptic_formula_of_rows {V : StableSpace k} {A' : TargetLevi V (C.E.levi i).Y}
    (N : MatchingLevi L (C.E.levi i) A') (lim : π.transfer.OccupiedLimits L)
    (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T C P Q (π.source.centre c))
    (sep : Separates (C.E.levi i).Y Ω)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (row : ∀ f (p : Ω), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (p : m.LowerPlacements (C.E.levi i)) (r : π.CompactRow T m)
    (hZ : Function.Surjective π.lift) (hz : Z.Z ≤ centralPoints (C.E.levi i).Y.H)
    (θ : ∀ f, m.θM f ∈ Z.orbital h) :
    (d.localize (.inr v)).IsElliptic ∧
      Nonempty (a.Corrected T h π U m (H.cuspidal laws (fun j => (des j).levi))) := by
  have g := N.germs_of_rows π.transfer T lim ih dev regular rows
  have hu := LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal A hm eqs
  exact a.elliptic_formula_of_local T h π des m A hm eqs ih
    (HasLocalRepresentatives.of_germsOn (π.input T) hu (g.mono (subset_univ Ω)))
    sep smooth hc row p r hZ hz θ

end SupplementaryDatum
end Langlands.Stabilization.Geometric
