import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Global.AdelicLocalDensity

/-! # Uniform membership in open finite product levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

local notation "V" => Langlands.Global.FinitePlace k
local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "π" => finiteTensorProjection k G

/-- The finite adelic set defined by all the given levels. -/
def similitudeProductLevel (J : ∀ v, OpenSubgroup (Gv v)) : Set Af :=
  {x | ∀ v, π v x ∈ J v}

/-- Membership outside finitely many places, with the exceptional set uniform
on a compact set of adelic points. -/
theorem eventually_mem_similitudeProductLevel (J : ∀ v, OpenSubgroup (Gv v))
    (ho : IsOpen (similitudeProductLevel (G := G) J)) {K : Set A} (hc : IsCompact K) :
    ∀ᶠ v in cofinite, ∀ x ∈ K, atPlace k G (.inr v) x ∈ J v := by
  classical
  let W (s : Finset (Place k)) := {x : A |
    finite k G ((truncate k G s x)⁻¹ * x) ∈ similitudeProductLevel (G := G) J}
  have he (x : A) (s : Finset (Place k)) :
      x ∈ W s ↔ ∀ v : V, Sum.inr v ∉ s → atPlace k G (.inr v) x ∈ J v := by
    change (∀ v, π v (finite k G ((truncate k G s x)⁻¹ * x)) ∈ J v) ↔ _
    simp only [finiteTensorProjection_finite, map_mul, map_inv, atPlace_truncate]
    constructor
    · intro h v hv
      simpa only [ite_eq_right hv, inv_one, one_mul] using h v
    · intro h v
      split_ifs with hv
      · rw [inv_mul_cancel]
        exact (J v).one_mem
      · rw [inv_one, one_mul]
        exact h v hv
  have hw (s : Finset (Place k)) : IsOpen (W s) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hb : (1 : Af) ∈ similitudeProductLevel (G := G) J := fun v => by rw [map_one]; exact (J v).one_mem
    have ht : Tendsto (fun z : A => finite k G (x⁻¹ * z)) (𝓝 x) (𝓝 1) := by
      rw [← map_one (finite k G)]
      apply ((finite k G).continuous.tendsto 1).comp
      simpa only [inv_mul_cancel] using
        (show Continuous (fun z : A => x⁻¹ * z) from continuous_const.mul continuous_id).tendsto x
    filter_upwards [ht (ho.mem_nhds hb)] with z hz
    apply (he z s).mpr
    intro v hv
    have hzv := hz v
    rw [finiteTensorProjection_finite, map_mul, map_inv] at hzv
    have h := (J v).mul_mem ((he x s).mp hx v hv) hzv
    rw [mul_inv_cancel_left] at h
    exact h
  have hcov : K ⊆ ⋃ s, W s := by
    intro x _
    have hb : (1 : Af) ∈ similitudeProductLevel (G := G) J := fun v => by rw [map_one]; exact (J v).one_mem
    have ht : Tendsto (fun s => finite k G ((truncate k G s x)⁻¹ * x)) atTop (𝓝 1) := by
      rw [← map_one (finite k G)]
      apply ((finite k G).continuous.tendsto 1).comp
      simpa only [inv_mul_cancel] using (tendsto_truncate k G x).inv.mul
        (tendsto_const_nhds (x := x))
    obtain ⟨s, hs⟩ := (ht.eventually (ho.eventually_mem hb)).exists
    exact Set.mem_iUnion.mpr ⟨s, hs⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover W hw hcov
  have hfin : ∀ᶠ v : V in cofinite, Sum.inr v ∉ t.biUnion id :=
    (Function.Injective.tendsto_cofinite Sum.inr_injective)
      ((t.biUnion id).finite_toSet.compl_mem_cofinite)
  filter_upwards [hfin] with v hv x hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact (he x s).mp hxs v fun h => hv (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)

/-- Every automorphism of the group scheme preserves the local levels
at all but finitely many places of a compact open product. -/
theorem eventually_map_similitudeProductLevel (J : ∀ v, OpenSubgroup (Gv v))
    (ho : IsOpen (similitudeProductLevel (G := G) J)) (hc : IsCompact (similitudeProductLevel (G := G) J))
    (τ : Aut G) :
    ∀ᶠ v : V in cofinite, (J v).toSubgroup.map
      (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) = (J v).toSubgroup := by
  let K := ofFinite k G '' similitudeProductLevel (G := G) J
  have hK : IsCompact K := hc.image (ofFinite k G).continuous
  have hl (v : V) (x : Gv v) (hx : x ∈ J v) : ∃ a ∈ K, atPlace k G (.inr v) a = x := by
    let b := finite k G (ofPlace k G (.inr v) x)
    refine ⟨ofFinite k G b, ⟨b, ?_, rfl⟩, ?_⟩
    · intro w
      unfold b
      rw [finiteTensorProjection_finite]
      by_cases hw : w = v
      · subst w
        rwa [atPlace_ofPlace_same]
      · rw [atPlace_ofPlace_of_ne k G _ _ (fun h => hw (Sum.inr.inj h))]
        exact (J w).one_mem
    · rw [← finiteTensorProjection_finite, finite_ofFinite]
      unfold b
      rw [finiteTensorProjection_finite, atPlace_ofPlace_same]
  filter_upwards [eventually_mem_similitudeProductLevel (G := G) J ho (hK.image (adelicAut k τ).continuous),
    eventually_mem_similitudeProductLevel (G := G) J ho (hK.image (adelicAut k τ).symm.continuous)] with v h h'
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hl v x hx
    have hw := h (adelicAut k τ a) ⟨a, ha, rfl⟩
    rw [adelicAut_apply, atPlace_map] at hw
    exact hw
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := hl v x hx
    refine ⟨_, h' ((adelicAut k τ).symm a) ⟨a, ha, rfl⟩, ?_⟩
    rw [← atPlace_map, ← adelicAut_apply, ContinuousMulEquiv.apply_symm_apply]

end Langlands.BaseChange.Unitary
