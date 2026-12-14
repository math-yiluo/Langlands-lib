import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.AffinePointTotallyDisconnected
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Refining a tensor level to fix finitely many local components -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Hecke.TestFunction
open scoped CategoryTheory.MonObj CompactlySupported NumberField

namespace Langlands.BaseChange.Unitary

private theorem exists_periodic_sublevel {X : Type} [Group X] [TopologicalSpace X]
    (θ : X →* X) (hc : Continuous θ) (l : ℕ) (hl : 0 < l)
    (hp : ∀ x, θ^[l] x = x) (J : OpenSubgroup X) :
    ∃ K : OpenSubgroup X, K ≤ J ∧ K.toSubgroup.map θ = K.toSubgroup := by
  let K : OpenSubgroup X := {
    carrier := ⋂ i : Fin l, θ^[i.val] ⁻¹' (J : Set X)
    one_mem' := Set.mem_iInter.mpr fun i => by
      rw [Set.mem_preimage, iterate_map_one]; exact J.one_mem
    mul_mem' := fun hx hy => Set.mem_iInter.mpr fun i => by
      rw [Set.mem_preimage, iterate_map_mul]
      exact J.mul_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)
    inv_mem' := fun hx => Set.mem_iInter.mpr fun i => by
      rw [Set.mem_preimage, iterate_map_inv]; exact J.inv_mem (Set.mem_iInter.mp hx i)
    isOpen' := isOpen_iInter_of_finite fun i => J.isOpen.preimage (hc.iterate i.val) }
  have he (x : X) : x ∈ K ↔ ∀ i : Fin l, θ^[i.val] x ∈ J := Set.mem_iInter
  have hK : K ≤ J := fun x hx => (he x).mp hx ⟨0, hl⟩
  have hs (x : X) (hx : x ∈ K) : θ x ∈ K := by
    rw [he]
    intro i
    rw [← Function.iterate_succ_apply]
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h | h
    · rw [h, hp]; exact hK hx
    · exact (he x).mp hx ⟨_, h⟩
  refine ⟨K, hK, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hs x hx
  · intro x hx
    have hpow (m : ℕ) : θ^[m] x ∈ K := by
      induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact hs _ ih
    refine ⟨_, hpow (l - 1), ?_⟩
    rw [← Function.iterate_succ_apply' θ (l - 1) x, show (l - 1).succ = l by omega, hp]

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)

local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "π" => finiteTensorProjection k G

/-- Shrink the levels at the retained places, keeping every measure unchanged. -/
def SimilitudeTensorLevel.shrink (J : ∀ v, OpenSubgroup (Gv v))
    (hJ : ∀ v, J v ≤ U.level v) (he : ∀ v ∉ S, J v = U.level v) :
    SimilitudeTensorLevel k G S where
  level := J
  compactLevel v := (U.compactLevel v).of_isClosed_subset (J v).isClosed (hJ v)
  compactProduct := by
    refine U.compactProduct.of_isClosed_subset ?_ (fun _ hx v => hJ v (hx v))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => (J v).isClosed.preimage (π v).continuous
  openProduct := by
    have h : {x : Af | ∀ v, π v x ∈ J v} = {x : Af | ∀ v, π v x ∈ U.level v} ∩
        ⋂ v ∈ S, (π v) ⁻¹' (J v : Set (Gv v)) := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun hx => ⟨fun v => hJ v (hx v), fun v _ => hx v⟩, ?_⟩
      rintro ⟨hx, hx'⟩ v
      by_cases hv : v ∈ S
      · exact hx' v hv
      · rw [he v hv]; exact hx v
    rw [h]
    exact U.openProduct.inter (isOpen_biInter_finset fun v _ => (J v).isOpen.preimage (π v).continuous)
  finiteMeasure := U.finiteMeasure
  infiniteMeasure := U.infiniteMeasure
  finiteHaar := U.finiteHaar
  infiniteHaar := U.infiniteHaar
  localMeasure := U.localMeasure
  unitVolume v hv := by rw [he v hv]; exact U.unitVolume v hv
  productMeasure := U.productMeasure
  finiteProductMeasure T hT C hC := by
    rw [← U.finiteProductMeasure T hT C hC]
    congr 1
    ext x
    have h (v : V) (hv : v ∉ T) := he v (fun hv' => hv (hT hv'))
    simp only [Set.mem_ofPred]
    apply and_congr_right
    intro _
    exact forall_congr' fun v => forall_congr' fun hv => by rw [h v hv]

/-- A periodic continuous twist allows all retained components to be fixed
on a stable refinement of the supplied tensor level. -/
theorem SimilitudeTensorLevel.exists_fixed_refinement
    (θ : ∀ v, Gv v →* Gv v) (hc : ∀ v, Continuous (θ v))
    (l : ℕ) (hl : 0 < l) (hp : ∀ v x, (θ v)^[l] x = x)
    (ht : ∀ v ∉ S, (U.level v).toSubgroup.map (θ v) = (U.level v).toSubgroup)
    (b : ∀ v, SchwartzBruhat (Gv v)) :
    ∃ J : ∀ v, OpenSubgroup (Gv v), (∀ v, J v ≤ U.level v) ∧ (∀ v ∉ S, J v = U.level v) ∧
      (∀ v, (J v).toSubgroup.map (θ v) = (J v).toSubgroup) ∧
      ∀ v ∈ S, ∀ (x y : J v) (z : Gv v), b v (x * z * y) = b v z := by
  classical
  have h (v : V) : ∃ J : OpenSubgroup (Gv v), J ≤ U.level v ∧ (v ∉ S → J = U.level v) ∧
      J.toSubgroup.map (θ v) = J.toSubgroup ∧ (v ∈ S → b v ∈ biInvariant J.toSubgroup J.toSubgroup) := by
    by_cases hv : v ∈ S
    · let : TotallyDisconnectedSpace (Gv v) := placeGroupPoints_totallyDisconnectedSpace k G v
      obtain ⟨R, hr, _, hR⟩ := commonCompactOpenBiInvariance (Gv v) {b v} (U.level v)
      obtain ⟨J, hj, hj'⟩ := exists_periodic_sublevel (θ v) (hc v) l hl (hp v) R
      exact ⟨J, le_trans hj hr, fun hn => (hn hv).elim, hj', fun _ =>
        biInvariant_antitone hj hj (hR _ (Finset.mem_singleton_self _))⟩
    · exact ⟨U.level v, le_rfl, fun _ => rfl, ht v hv, fun h => (hv h).elim⟩
  choose J hj he hm hb using h
  refine ⟨J, hj, he, hm, ?_⟩
  intro v hv x y z
  exact ((hb v hv).2 y _).trans ((hb v hv).1 x z)

end Langlands.BaseChange.Unitary
