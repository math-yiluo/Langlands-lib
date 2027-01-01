import Langlands.Stabilization.Geometric.LocalOrdinaryFormula
import Langlands.Stabilization.Geometric.LocalAuxiliaryCharacterValues
import Langlands.Stabilization.Geometric.LocalSupplementaryProjection

/-! # Transfer and the projected ordinary and supplementary values -/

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
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)

omit [CharZero k] in
/-- Additive induction on the fibres of the auxiliary class parameter. -/
theorem AuxiliaryHeight.induction_fibre {Y : StableSpace k} (J : AuxiliaryHeight Y B)
    (p : stableGeom Y → Prop) (δ : stableGeom Y)
    (fibre : ∀ (c : J.fibres.T) (d : stableGeom Y),
      d.val ∈ geometricAt Y.tests (classFilter J.parameter.index c) → p d)
    (zero : p 0) (add : ∀ d d', p d → p d' → p (d + d')) : p δ := by
  suffices ∃ h : δ.val ∈ stableGeom Y, p ⟨δ.val, h⟩ from this.choose_spec
  refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter J.parameter.index c))
    (motive := fun x => ∃ h : x ∈ stableGeom Y, p ⟨x,h⟩) (J.supported_parts δ) ?_ ?_ ?_
  · intro c x hx
    have hf : FiniteOrbits (rationalTwist Y.θ) (J.fibres.Q.value ⁻¹' {c}) :=
      J.fibres.jordan.finiteOrbits (J.fibres.reps c) fun s h => by simp [h]
    have hm : x ∈ stableGeom Y := by
      apply stable_supported_le Y J.fibres.Q hf
      rw [J.parameter.supported_eq_sum (finite_singleton c), iSup_singleton]
      exact hx
    exact ⟨hm, fibre c _ hx⟩
  · exact ⟨Submodule.zero_mem _, zero⟩
  · rintro x y ⟨hx, px⟩ ⟨hy, py⟩
    exact ⟨Submodule.add_mem _ hx hy, add ⟨x,hx⟩ ⟨y,hy⟩ px py⟩

namespace AuxiliaryProjection

variable (P : AuxiliaryProjection L G e H Z)

theorem transfer_fibre (c : H.fibres.T) {δ : Dist e.Y.tests}
    (hd : δ ∈ geometricAt e.Y.tests (classFilter H.parameter.index c)) :
    e.transfer.dualMap δ ∈ P.source.parameter.supported {P.transfer.norm c} := by
  rw [P.source.parameter.supported_eq_sum (finite_singleton _), iSup_singleton]
  exact P.transfer.geometricAt_map c ⟨δ,hd,rfl⟩

include P in
theorem transfer_geometric (δ : stableGeom e.Y) : e.transfer.dualMap δ.val ∈ sourceGeom M := by
  refine H.induction_fibre (fun d => e.transfer.dualMap d.val ∈ sourceGeom M) δ ?_ ?_ ?_
  · intro c d hd
    have hm := P.transfer_fibre c hd
    by_cases h : (P.source.param.fibre (P.transfer.norm c)).Nonempty
    · rw [P.source.supported ⟨_,h⟩] at hm
      exact hm.1
    · rw [P.source.supported_empty h hm]
      exact Submodule.zero_mem _
  · simp
  · intro x y hx hy
    rw [Submodule.coe_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- The ordinary geometric argument associated to a stable auxiliary distribution. -/
def transferArgument : stableGeom e.Y →ₗ[ℂ] SourceCentre.arguments P.source.ordinary :=
  (e.transfer.dualMap.comp (stableGeom e.Y).subtype).codRestrict _ fun δ =>
    ⟨by rw [SourceHeight.Evaluations.ordinary_dual]; exact Submodule.mem_top,
      P.transfer_geometric δ⟩

/-- If two rows are negatives under transfer, the equality persists when
separate compact inputs are used at the projected heights. -/
theorem heightTransfer (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)
    (h : ∀ δ, U δ = -I (e.transfer.dualMap δ.val)) (δ : stableGeom e.Y) (f : G.zeroTests T) :
    H.byStableHeight (P.input T) U δ f =
      -G.projected P.source L (G.zeroTests T) I (e.transfer.dualMap δ.val) f := by
  refine H.induction_fibre (fun d => H.byStableHeight (P.input T) U d f =
    -G.projected P.source L (G.zeroTests T) I (e.transfer.dualMap d.val) f) δ ?_ ?_ ?_
  · intro c d hd
    rw [H.byStableHeight_fibre _ _ d hd, h, LinearMap.neg_apply]
    have hm := P.transfer_fibre c hd
    by_cases hc : (P.source.param.fibre (P.transfer.norm c)).Nonempty
    · rw [P.source.supported ⟨_,hc⟩] at hm
      rw [G.projected_fibre P.source L (G.zeroTests T) I f ⟨_,hc⟩ hm]
      change -I _ (G.sliceClass (leviHeight L.L (P.project (H.height c))) f.val) = _
      rw [P.norm_height]
    · rw [P.source.supported_empty hc hm]
      simp
  · simp
  · intro x y hx hy
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, hx, hy, neg_add]

end AuxiliaryProjection

namespace SupplementaryDatum

variable {F : Type} [Field F] [NumberField F] {W : Setting F}
  {d : W.Datum} {v : FinitePlace F} {t : LocalTriplet X} {C : ComparisonInputs t L}
  {i : C.E.Idx} {a : SupplementaryDatum d v (C.E.levi i)}
  {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  {Z : FullCentre (C.E.levi i).Y} {h : H.HeightComparison D}
  {P : AuxiliaryProjection L G (C.E.levi i) H Z}
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}
  {K : Type*} {Y : K → SourceSpace k} {N : ∀ j, SourceLevi M (Y j)}
  {C₀ : SourceCentre M} {T}
  {w : SourceCentre.OrdinaryIntegrals G C₀ P.source T C}
  {ε : G.zeroTests T →ₗ[ℂ] C₀.cuspidal P.source.ordinary N}
  {V : Submodule ℂ H.orbital} {ε' : G.zeroTests T →ₗ[ℂ] V}

set_option maxHeartbeats 800000 in
/-- On any common geometric lift, the supplementary value is the negative
of the ordinary value on the transferred argument. -/
theorem RealizesAt.character_transfer (r : a.RealizesAt (P.input T) U ε') (inc : V ≤ Z.orbital h)
    (A : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : A.Matched (C.stable i)) (eqs : A.Equations C.invariant.integral IE U)
    (hw : w.Evaluates ε) (δ : stableGeom (C.E.levi i).Y) (f : G.zeroTests T) :
    Z.extendCharacter h ((Z.projectCharacter h).rangeRestrict δ) (Submodule.inclusion inc (ε' f)) =
      -C₀.extendCharacter P.source.ordinary
        ((C₀.projectCharacter P.source.ordinary).rangeRestrict (P.transferArgument δ)) (ε f).val := by
  have hu (x : stableGeom (C.E.levi i).Y) :
      U x = -weightedDefect C ((C.E.levi i).transfer.dualMap x.val) :=
    (LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal A hm eqs x).trans
      (individualDifference_eq C i x.property)
  rw [r.character_value, r.descend_project, P.heightTransfer T _ _ hu,
    hw, w.endoscopic, w.invariant, weightedDefect,
    G.projected_sub _ _ _ _ _ (P.transfer_geometric δ)]
  rfl

end SupplementaryDatum
end Langlands.Stabilization.Geometric
