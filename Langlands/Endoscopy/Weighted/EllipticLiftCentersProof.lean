import Langlands.Endoscopy.Weighted.EllipticLiftCenters
import Langlands.Endoscopy.Weighted.InducedCenterIntersectionsProof
import Langlands.Endoscopy.Weighted.LeviCenterProductProof
import Langlands.Endoscopy.Weighted.RealDualTorusProof

/-! # Ellipticity and connected fixed centres in a family of lifts -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-! ### Real directions and identity components -/

/-- Real directions grow with the subgroup. -/
theorem torusDirections_mono {R S : Subgroup (DualTorus D)} (h : R ≤ S) :
    torusDirections D R ≤ torusDirections D S :=
  fun _ hv y hy => hv y fun t ht => hy t (h ht)

/-- The inclusion of subgroups is continuous for the evaluation topologies, so it
carries the identity component into the identity component. -/
theorem dualNeutral_mono {S S' : Subgroup (DualTorus D)} (h : S ≤ S') :
    dualNeutral D S ≤ dualNeutral D S' := by
  let ev : S →* (D.Y → ℂˣ) :=
    { toFun := fun t y => t.val (ofAdd y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ev' : S' →* (D.Y → ℂˣ) :=
    { toFun := fun t y => t.val (ofAdd y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let _ : TopologicalSpace S := TopologicalSpace.induced ev inferInstance
  let _ : IsTopologicalGroup S := isTopologicalGroup_induced ev
  let _ : TopologicalSpace S' := TopologicalSpace.induced ev' inferInstance
  let _ : IsTopologicalGroup S' := isTopologicalGroup_induced ev'
  change (Subgroup.connectedComponentOfOne S).map S.subtype ≤
    (Subgroup.connectedComponentOfOne S').map S'.subtype
  rintro _ ⟨a, ha, rfl⟩
  let ι : S →* S' := Subgroup.inclusion h
  have hι : Continuous ι := continuous_induced_rng.mpr continuous_induced_dom
  have hsub := hι.image_connectedComponent_subset (1 : S)
  rw [map_one] at hsub
  exact ⟨ι a, hsub ⟨a, ha, rfl⟩, rfl⟩

section RealDirections

variable (hR : RealDualTorusStatement D D)
include hR

/-- Every real direction is a direction of the subtorus it spans. -/
theorem le_torusDirections_realSubtorus (U : Submodule ℝ (DualDirections D)) :
    U ≤ torusDirections D (realSubtorus D U) := by
  intro v hv y hy
  have hy' : y ∈ vanishingLattice D
      (torusDirections D (latticeAnnihilator (vanishingLattice D U))) :=
    fun w hw => hw y hy
  rw [hR.2.2.1] at hy'
  obtain ⟨n, hn, hny⟩ := hy'
  apply (nsmul_eq_zero_iff_right hn.ne').mp
  rw [← map_nsmul]
  exact hny v hv

variable {S : Subgroup (DualTorus D)} (hS : IsTorusKernel D S)
include hS

theorem isTorusKernel_dualNeutral : IsTorusKernel D (dualNeutral D S) := by
  rw [(hR.2.2.2 S hS).1]
  exact ⟨_, rfl⟩

theorem torusDirections_dualNeutral :
    torusDirections D (dualNeutral D S) = torusDirections D S := by
  refine le_antisymm (torusDirections_mono (dualNeutral_le D S)) ?_
  rw [(hR.2.2.2 S hS).1]
  exact le_torusDirections_realSubtorus hR _

theorem relIndex_dualNeutral_ne_zero : (dualNeutral D S).relIndex S ≠ 0 :=
  ((hR.2.2.2 S hS).2 _ (isTorusKernel_dualNeutral hR hS)).mpr
    (torusDirections_dualNeutral hR hS).ge

end RealDirections

/-! ### Fixed centres of placed dual groups -/

section Intersections

variable (hI : InducedCenterIntersectionsStatement D Γ)
include hI

/-- With the full coordinate torus the fixed centre of the larger group lies in
the fixed centre of the smaller one. -/
theorem PlacedDual.fixed_le_of_torus_eq_top {A B : PlacedDual D Γ} (hl : B.LiesIn A)
    (ha : A.AgreesOnCenter B) (ht : B.torus = ⊤) : A.fixed ≤ B.fixed := by
  have he := hI.1 A B hl ha
  rw [ht, inf_top_eq] at he
  rw [← he]
  exact inf_le_right

theorem PlacedDual.fixed_le_of_fullRankIn {A B : PlacedDual D Γ} (h : B.FullRankIn A) :
    A.fixed ≤ B.fixed := by
  have hA : A.fixed ≤ B.torus := by
    rw [h.torus]
    exact Subgroup.map_le_range _ _
  calc A.fixed = A.fixed ⊓ B.torus := (inf_eq_left.mpr hA).symm
    _ = A.center ⊓ B.fixed := (hI.1 A B h.inclusion h.agreement).symm
    _ ≤ B.fixed := inf_le_right

end Intersections

/-! ### The family of lifts -/

/-- A subgroup containing one of finite relative index has finite relative index. -/
private theorem relIndex_ne_zero_of_le {H K L : Subgroup (DualTorus D)} (hle : H ⊓ L ≤ K)
    (h : H.relIndex L ≠ 0) : K.relIndex L ≠ 0 := by
  rw [← Subgroup.inf_relIndex_right] at h
  exact mt (Subgroup.relIndex_eq_zero_of_le_left hle) h

/-- The statement follows from the restriction of centrality and the intersections on
p. 168, the Levi product of fixed centres and the real-direction test for finite index. -/
theorem ellipticLiftCenters_of (hI : InducedCenterIntersectionsStatement D Γ)
    (hL : LeviCenterProductStatement D) (hR : RealDualTorusStatement D D) :
    EllipticLiftCentersStatement D Γ := by
  refine ⟨fun A B h => PlacedDual.fixed_le_of_fullRankIn hI h, fun X P hS => ⟨fun hT => ?_, fun hO => ?_⟩⟩
  · obtain ⟨hMM', hGM', hGind⟩ := hI.2 X P hT
    obtain ⟨kfM, kfG, -, -⟩ := hL _ _ hS.original
    obtain ⟨kM', -, -, -⟩ := hL _ _ (hS.induced X.toLiftCoset.base)
    have hfMT : X.fixedM ≤ twistFixed D P.θ := by rw [P.fixM]; exact inf_le_right
    have hfGT : X.fixedG ≤ twistFixed D P.θ := by rw [P.fixG]; exact inf_le_right
    have hNM' : dualNeutral D X.fixedM ≤ X.M' := by
      have h := le_inf (dualNeutral_le D X.fixedM) (dualNeutral_mono hfMT)
      rw [← hMM'] at h
      exact h.trans inf_le_right
    have hdir : torusDirections D X.fixedM = torusDirections D X.M' := by
      refine le_antisymm ?_ ?_
      · rw [← torusDirections_dualNeutral hR kfM]
        exact torusDirections_mono hNM'
      · refine ((hR.2.2.2 _ kM').2 _ kfM).mp (relIndex_ne_zero_of_le (H := X.M) ?_ X.levi_elliptic)
        rw [hMM']
        exact inf_le_left
    refine ⟨hdir, ?_, relIndex_dualNeutral_ne_zero hR kM', fun q => ?_⟩
    · rw [(hR.2.2.2 _ kfM).1, (hR.2.2.2 _ kM').1, hdir]
    · obtain ⟨-, kInd, -, -⟩ := hL _ _ (hS.induced q)
      have hNG : dualNeutral D X.fixedG ≤ X.induced q := by
        have h := le_inf (dualNeutral_le D X.fixedG) (dualNeutral_mono hfGT)
        rw [← hGM', ← hGind q] at h
        exact h.trans inf_le_right
      have hle : torusDirections D X.fixedG ≤ torusDirections D (X.induced q) := by
        rw [← torusDirections_dualNeutral hR kfG]
        exact torusDirections_mono hNG
      refine ⟨hle, fun h => le_antisymm hle ?_, fun h => ?_⟩
      · refine ((hR.2.2.2 _ kInd).2 _ kfG).mp (relIndex_ne_zero_of_le (H := X.G) ?_ h)
        rw [hGind q, hGM']
        exact inf_le_left
      · have hN := ((hR.2.2.2 _ kInd).2 _ (isTorusKernel_dualNeutral hR kfG)).mpr
          (by rw [torusDirections_dualNeutral hR kfG, h])
        exact relIndex_ne_zero_of_le (inf_le_left.trans
          ((dualNeutral_le D X.fixedG).trans X.fixedG_le)) hN
  · have hMM' : X.M ≤ X.M' := by
      rw [hO.M, P.fixM, P.fixM']
      exact inf_le_left.trans (PlacedDual.fixed_le_of_torus_eq_top hI
        (PlacedDual.liesIn_of_isInduced P.initial) hO.actionM hO.torusM)
    refine ⟨hMM', fun q => ⟨?_, ?_⟩⟩
    · obtain ⟨z, hz⟩ := q.property
      rw [hO.G, P.fixG, P.fixGs q]
      exact inf_le_left.trans (PlacedDual.fixed_le_of_torus_eq_top hI
        (PlacedDual.liesIn_of_isInduced (P.induced q z hz)) (hO.actionG q) (hO.torusG q))
    · obtain ⟨kfM, -, -, -⟩ := hL _ _ hS.original
      obtain ⟨kM', -, hind, hprod⟩ := hL _ _ (hS.induced q)
      have hdir : torusDirections D X.fixedM = torusDirections D X.M' := by
        refine le_antisymm (torusDirections_mono (by rw [← hO.M]; exact hMM')) ?_
        refine ((hR.2.2.2 _ kM').2 _ kfM).mp (relIndex_ne_zero_of_le (H := X.M) ?_ X.levi_elliptic)
        rw [hO.M]
        exact inf_le_left
      have hN : dualNeutral D X.M' ≤ X.M := by
        rw [(hR.2.2.2 _ kM').1, ← hdir, ← (hR.2.2.2 _ kfM).1, hO.M]
        exact dualNeutral_le D _
      refine le_antisymm ?_ (sup_le hind hMM')
      rw [hprod]
      exact sup_le_sup_left hN _

/-- Ellipticity of lifts and the fixed centres in twisted and ordinary induction. -/
theorem ellipticLiftCenters (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] :
    EllipticLiftCentersStatement D Γ :=
  ellipticLiftCenters_of (inducedCenterIntersections D Γ) (leviCenterProduct D) (realDualTorus D D)

end Langlands.Endoscopy.Weighted
