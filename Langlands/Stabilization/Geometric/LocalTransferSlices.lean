import Langlands.Stabilization.Geometric.LocalProjectedTransfer

/-! # Compact representatives of transferred values at each height -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {X M : SourceSpace k} {B : Type} [AddCommGroup B]

/-- On each height, one compact orbital class represents the form on every
stable geometric distribution supported on a class of that height. -/
def AuxiliaryHeight.HasHeightRepresentatives {Y : StableSpace k} (H : AuxiliaryHeight Y B)
    (l : Module.Dual ℂ (stableGeom Y)) : Prop :=
  ∀ b : B, ∃ x : Y.tests.Q, ∀ (c : H.fibres.T) (δ : stableGeom Y),
    δ.val ∈ geometricAt Y.tests (classFilter H.parameter.index c) →
    H.height c = b → δ.val x = l δ

namespace AuxiliaryProjection

variable [CharZero k] {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  (P : AuxiliaryProjection L G e H Z) (C₀ : SourceCentre M)

/-- Evaluate an ordinary almost compact class on the transfer of a stable argument. -/
def pullForm (u : (C₀.orbitals P.source.ordinary).Q) : Module.Dual ℂ (stableGeom e.Y) :=
  ((C₀.form P.source.ordinary).flip u).comp P.transferArgument

open SourceHeight Local.HeightChart in
theorem pullForm_fibre (g : C₀.tests) (c : H.fibres.T) (δ : stableGeom e.Y)
    (hd : δ.val ∈ geometricAt e.Y.tests (classFilter H.parameter.index c)) :
    δ.val (e.transfer (sourceComponent M (P.project (H.height c)) (C₀.values g))) =
      P.pullForm C₀ ((C₀.orbitals P.source.ordinary).classOf g) δ := by
  have hm := P.transfer_fibre c hd
  rw [P.source.parameter.supported_eq_sum (finite_singleton _), iSup_singleton] at hm
  rw [P.norm_height]
  change _ = ∑ᶠ y, e.transfer.dualMap δ.val (sourceComponent M y (C₀.values g))
  symm
  refine finsum_eq_single _ (P.source.height (P.transfer.norm c)) ?_
  intro y hy
  rw [P.source.slice _ _ hm]
  simp [point, Ne.symm hy]

theorem pullForm_representatives (u : (C₀.orbitals P.source.ordinary).Q) :
    H.HasHeightRepresentatives (P.pullForm C₀ u) := by
  obtain ⟨g, rfl⟩ := (C₀.orbitals P.source.ordinary).kernel.mkQ_surjective u
  intro b
  refine ⟨e.transfer (SourceHeight.sourceComponent M (P.project b) (C₀.values g)), ?_⟩
  rintro c δ hd rfl
  exact P.pullForm_fibre C₀ g c δ hd

theorem pullForm_empty (u : (C₀.orbitals P.source.ordinary).Q) (c : H.fibres.T)
    (hc : ¬(P.source.param.fibre (P.transfer.norm c)).Nonempty) (δ : stableGeom e.Y)
    (hd : δ.val ∈ geometricAt e.Y.tests (classFilter H.parameter.index c)) :
    P.pullForm C₀ u δ = 0 := by
  have hz : P.transferArgument δ = 0 :=
    Subtype.ext (P.source.supported_empty hc (P.transfer_fibre c hd))
  rw [pullForm, LinearMap.comp_apply, hz, map_zero]

end AuxiliaryProjection

namespace SupplementaryDatum

variable [CharZero k] {F : Type} [Field F] [NumberField F] {W : Setting F}
  {d : W.Datum} {v : FinitePlace F} {t : LocalTriplet X} {L : SourceLevi X M}
  {C : ComparisonInputs t L} {G : SourceCentre X}
  {i : C.E.Idx} (a : SupplementaryDatum d v (C.E.levi i))
  {H : AuxiliaryHeight (C.E.levi i).Y B} {Z : FullCentre (C.E.levi i).Y}
  {P : AuxiliaryProjection L G (C.E.levi i) H Z}
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}
  {K : Type*} {Y : K → SourceSpace k} {N : ∀ j, SourceLevi M (Y j)}
  {C₀ : SourceCentre M} {Z₀ J : Type} {T : TranslatedUnipotent X Z₀ J}
  {θ : G.zeroTests T →ₗ[ℂ] C₀.tests} {κ : G.zeroTests T →ₗ[ℂ] C₀.compactTests}
  {ρ : G.zeroTests T →ₗ[ℂ] C₀.cuspidal P.source.ordinary N}

include a in
/-- On a nonprincipal transfer the comparison sum gives the proper terms.
The full quasi-split integral includes the supplementary term and its
difference from the transferred invariant integral is zero. -/
theorem comparison_and_full (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (δ : stableGeom (C.E.levi i).Y) :
    C.E.integral C.stable ((C.E.levi i).transfer.dualMap δ.val) = A.properSum δ ∧
      IE δ - C.invariant.integral ((C.E.levi i).transfer.dualMap δ.val) = 0 ∧
      weightedDefect C ((C.E.levi i).transfer.dualMap δ.val) = -U δ := by
  have hu := (LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal A hm eqs δ).trans
    (individualDifference_eq C i δ.property)
  have hd := neg_eq_iff_eq_neg.mp hu.symm
  refine ⟨?_, sub_eq_zero.mpr (eqs δ).2, hd⟩
  rw [weightedDefect, LinearMap.sub_apply, ← (eqs δ).2, (eqs δ).1] at hd
  exact (sub_eq_iff_eq_add.mp hd).trans (by abel)

include a in
/-- Given an independent realization `ρ` of the projected comparison
defect, transfer its negative at each height. The full quasi-split
difference in (3.1) alone does not supply this hypothesis. -/
theorem representatives_of_comparison (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (r : C₀.Realizes (A := G.zeroTests T) P.source.ordinary N L
      (G.ordinaryValue P.source T C) θ ρ κ) (f : G.zeroTests T) :
    H.HasHeightRepresentatives ((H.byStableHeight (P.input T) U).flip f) := by
  have hu (x : stableGeom (C.E.levi i).Y) :
      U x = -weightedDefect C ((C.E.levi i).transfer.dualMap x.val) :=
    neg_eq_iff_eq_neg.mp (a.comparison_and_full A hm eqs x).2.2.symm
  suffices (H.byStableHeight (P.input T) U).flip f = P.pullForm C₀ (-(ρ f).val) by
    rw [this]
    exact P.pullForm_representatives C₀ _
  apply LinearMap.ext
  intro δ
  let hδ := P.transferArgument δ
  have hs : C₀.form P.source.ordinary hδ (ρ f).val = G.ordinaryValue P.source T C hδ.val f :=
    (r.singular f ⟨_, hδ.property.1⟩ hδ.property.2).2
  change H.byStableHeight (P.input T) U δ f = C₀.form P.source.ordinary hδ (-(ρ f).val)
  rw [P.heightTransfer T _ _ hu, map_neg, hs]
  rfl

end SupplementaryDatum
end Langlands.Stabilization.Geometric
