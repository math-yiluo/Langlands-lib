import Langlands.Global.HermitianPlaneCongruence
import Langlands.Global.HermitianFrameAxisHaar

/-! # Lifting a congruent plane vector on an idempotent summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Langlands.Shimura Set
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ : AlgebraInvolution R D} {e : R}

/-- On the indicated summand a perturbation of one has an inverse
with error in the same additive subgroup. -/
def HasPlanePivot (e : R) (I : AddSubgroup D) : Prop :=
  ∀ y : D, y - 1 ∈ I → e • (y - 1) = y - 1 → ∃ t : Dˣ, (t:D) = y ∧ (↑t⁻¹:D) - 1 ∈ I

theorem IsFrameFiltrationAt.planePivot [TopologicalSpace D] [IsTopologicalRing D] [T2Space D]
    {a : Dˣ} {s : R} {I : AddSubgroup D} {F : ℕ → AddSubgroup D}
    (h : IsFrameFiltrationAt σ a s e I F) : HasPlanePivot e I := by
  intro y hy he
  have hw : y-1 ∈ F 0 := he ▸ h.project hy
  obtain ⟨t,z,ht,hz,hi⟩ := h.toIsSeparatedCompactFiltration.exists_inv_correction 1 _ hw
    (fun n x hx => by simpa using h.mul hw hx)
    (fun n x hx => by simpa using h.mul hx hw)
  exact ⟨t,by simpa [add_comm] using ht,by simpa [hi] using h.le hz⟩

variable [Fintype ι] [DecidableEq ι] {O : Subring D} {n : ℕ} {c u : ι → D}
    {J : AddSubgroup (Option ι → Option ι → D)}
local notation "V" => ((ι → D) × D × D)
local notation "G" => pairingIsometries R (extendedFramePair σ c)
local notation "I" => frameScaledOrder O n
local notation "Q" => extendedFramePair σ c
local notation "P" => diagonalPair σ c

namespace IsPlaneCongruenceLevel
variable (H : IsPlaneCongruenceLevel σ c u O n J)

/-- Orbit of the level vector under the two-sided displacement conditions. -/
def orbit (b : D) : Set V := (fun g : G => g.val (planeLevelVector σ b)) '' H.subgroup

include H
omit [Fintype ι] [DecidableEq ι] in
theorem stable_scaled {x : D} (hx : x ∈ I) : σ x ∈ I := by
  obtain ⟨t,ht,rfl⟩ := mem_frameScaledOrder.mp hx
  exact mem_frameScaledOrder.mpr ⟨σ t,H.stable ht,(map_nsmul σ.linear n t).symm⟩

theorem maps_grid {g : G} (hg : g ∈ H.subgroup) {v : V} (hv : v ∈ planeGrid ι I) :
    g.val v ∈ planeGrid ι I := by
  have hi : v ∈ planeGrid ι O.toAddSubgroup :=
    ⟨fun i => frameScaledOrder_le (hv.1 i),frameScaledOrder_le hv.2.1,frameScaledOrder_le hv.2.2⟩
  simpa only [planeMovement_apply,sub_add_cancel] using
    (planeGrid ι I).add_mem (hg.1.1 (H.grid_subset hi)) hv

variable {b : D} (hc : ∀ i, σ (c i) = c i)

theorem orbit_sub (hb : b ∈ O) {v : V} (hv : v ∈ H.orbit b) :
    v - planeLevelVector σ b ∈ planeGrid ι I := by
  obtain ⟨g,hg,rfl⟩ := hv
  exact hg.1.1 (H.grid_subset ⟨fun _ => O.zero_mem,O.one_mem,O.neg_mem (H.stable hb)⟩)

theorem orbit_value {v : V} (hv : v ∈ H.orbit b) : Q v v = -(b + σ b) := by
  obtain ⟨g,hg,rfl⟩ := hv
  rw [g.property]
  simp [extendedFramePair,planeLevelVector,diagonalPair]

theorem scale_congruent (t : Dˣ) (ht : (t:D) - 1 ∈ I) (hi : (↑t⁻¹:D) - 1 ∈ I) :
    HasPlaneCongruence u O n J (planeScale σ c t) := by
  constructor
  · intro v hv
    rw [planeMovement_apply,planeScale_apply]
    refine ⟨fun i => ?_,?_,?_⟩
    · simp
    · change (t:D) * v.2.1 - v.2.1 ∈ I
      simpa only [sub_mul,one_mul] using mul_mem_frameScaledOrder ht hv.2.1
    · change σ (↑t⁻¹:D) * v.2.2 - v.2.2 ∈ I
      simpa only [σ.linear.map_sub,σ.apply_one,sub_mul,one_mul] using
        mul_mem_frameScaledOrder (H.stable_scaled hi) hv.2.2
  · have he : planeCongruenceBlock u (planeScale σ c t) = 0 := by
      funext i j
      cases i <;> simp [planeCongruenceBlock,planeMovement_apply,planeTest,planeRead]
    rw [he]; exact J.zero_mem

theorem scale_mem (t : Dˣ) (ht : (t:D) - 1 ∈ I) (hi : (↑t⁻¹:D) - 1 ∈ I) :
    planeScale σ c t ∈ H.subgroup :=
  ⟨H.scale_congruent t ht hi,H.scale_congruent t⁻¹ hi (by rwa [inv_inv])⟩

omit [DecidableEq ι] in
theorem pair_mem {p x : ι → D} (hp : ∀ i, p i ∈ I) (hx : ∀ i, c i * x i ∈ O) : P p x ∈ I := by
  apply (I).sum_mem
  intro i _
  rw [mul_assoc]
  exact mul_mem_frameScaledOrder (H.stable_scaled (hp i)) (hx i)

theorem shear_mem (p : ι → D) (r : D) (hr : P p p + (r + σ r) = 0)
    (hp : ∀ i, p i ∈ I) (hr' : r ∈ I) : planeShear σ c hc p r hr ∈ H.subgroup := by
  let g := planeShear σ c hc p r hr
  have hz (v : V) (hv : v.2.1 = 0) :
      planeRead (planeMovement g v) = 0 ∧ planeRead (planeMovement g⁻¹ v) = 0 := by
    constructor <;> funext i <;> cases i <;>
      simp [planeMovement_apply,g,planeShear,planeTranslation,planeRead,hv]
  have h₁ : planeCongruenceBlock u g = 0 := funext fun i => funext fun j =>
    congrFun (hz (planeTest u (Pi.single j 1)) rfl).1 i
  have h₂ : planeCongruenceBlock u g⁻¹ = 0 := funext fun i => funext fun j =>
    congrFun (hz (planeTest u (Pi.single j 1)) rfl).2 i
  change g ∈ H.subgroup
  refine ⟨⟨?_,h₁.symm ▸ J.zero_mem⟩,⟨?_,h₂.symm ▸ J.zero_mem⟩⟩
  · intro v hv
    rw [planeMovement_apply]
    change (v.1 + (fun i => p i * v.2.1), v.2.1, v.2.2 - P p v.1 + r * v.2.1) - v ∈ _
    refine ⟨fun i => ?_,by simp,?_⟩
    · simpa using mul_mem_frameScaledOrder (hp i) hv.2.1
    · change v.2.2 - P p v.1 + r * v.2.1 - v.2.2 ∈ I
      rw [show v.2.2 - P p v.1 + r * v.2.1 - v.2.2 = r * v.2.1 - P p v.1 by abel]
      exact (I).sub_mem (mul_mem_frameScaledOrder hr' hv.2.1) (H.pair_mem hp hv.1)
  · intro v hv
    let x := v.1 - fun i => p i * v.2.1
    have hx (i : ι) : c i * x i ∈ O := by
      rw [show x i = v.1 i - p i * v.2.1 from rfl,mul_sub]
      exact O.sub_mem (hv.1 i) (O.mul_mem (H.integral i) (O.mul_mem (frameScaledOrder_le (hp i)) hv.2.1))
    change (x,v.2.1,v.2.2 - r * v.2.1 + P p x) - v ∈ planeGrid ι I
    refine ⟨fun i => ?_,by simp,?_⟩
    · change v.1 i - p i * v.2.1 - v.1 i ∈ I
      rw [sub_right_comm,sub_self,zero_sub]
      exact (I).neg_mem (mul_mem_frameScaledOrder (hp i) hv.2.1)
    · change v.2.2 - r * v.2.1 + P p x - v.2.2 ∈ I
      rw [show v.2.2 - r * v.2.1 + P p x - v.2.2 = P p x - r * v.2.1 by abel]
      exact (I).sub_mem (H.pair_mem hp hx) (mul_mem_frameScaledOrder hr' hv.2.1)

include hc in
theorem lift (hb : b ∈ O) (v : V) (hv : v - planeLevelVector σ b ∈ planeGrid ι I)
    (hq : Q v v = -(b + σ b)) (t : Dˣ) (ht : (t:D) = v.2.1) (hi : (↑t⁻¹:D) - 1 ∈ I) :
    v ∈ H.orbit b := by
  let r := σ v.2.1 * v.2.2 + σ b
  have hr : P v.1 v.1 + (r + σ r) = 0 := by
    simp only [r,σ.apply_add,σ.apply_mul,σ.apply_apply]
    rw [← neg_add_cancel (b + σ b), ← hq,extendedFramePair]
    abel
  have hp (i : ι) : v.1 i ∈ I := by simpa [planeLevelVector] using hv.1 i
  have hy : v.2.1 - 1 ∈ I := hv.2.1
  have hz : v.2.2 + σ b ∈ I := by simpa [planeLevelVector] using hv.2.2
  have hz' : v.2.2 ∈ O := by simpa using O.sub_mem (frameScaledOrder_le hz) (H.stable hb)
  have hr' : r ∈ I := by
    have h := (I).add_mem (mul_mem_frameScaledOrder (H.stable_scaled hy) hz') hz
    simpa only [r,σ.linear.map_sub,σ.apply_one,sub_mul,one_mul,← add_assoc,sub_add_cancel] using h
  refine ⟨planeScale σ c t * planeShear σ c hc v.1 r hr,
    H.subgroup.mul_mem (H.scale_mem t (ht.symm ▸ hy) hi) (H.shear_mem hc _ _ hr hp hr'),?_⟩
  change (planeScale σ c t).val ((planeShear σ c hc v.1 r hr).val _) = _
  rw [planeScale_apply,planeShear_apply]
  simp [planeLevelVector,diagonalPair,r,← ht,← mul_assoc,← σ.apply_mul]
  rw [ht]

include hc in
/-- Once the complementary coordinates occur in the orbit, the level and
congruence conditions suffice on the summand with an invertible pivot. -/
theorem mem_orbit_iff (hb : b ∈ O) (he : HasPlanePivot e I) (v : V) : v ∈ H.orbit b ↔
    v - planeLevelVector σ b ∈ planeGrid ι I ∧ Q v v = -(b + σ b) ∧
    ∃ w ∈ H.orbit b, (1-e) • w = (1-e) • v := by
  refine ⟨fun hv => ⟨H.orbit_sub hb hv,H.orbit_value hv,v,hv,rfl⟩,?_⟩
  rintro ⟨hv,hq,w,hw,hwv⟩
  have hd : v-w ∈ planeGrid ι I := by
    simpa only [sub_sub_sub_cancel_right] using (planeGrid ι I).sub_mem hv (H.orbit_sub hb hw)
  have hf : e • (v-w) = v-w := by
    have hz : (1-e) • (v-w) = 0 := by rw [smul_sub,← hwv,sub_self]
    rw [sub_smul,one_smul] at hz
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨g,hg,rfl⟩ := hw
  let x := g.val.symm v
  have hu : (g⁻¹).val (v - g.val (planeLevelVector σ b)) = x - planeLevelVector σ b := by
    change g.val.symm (v - g.val _) = _
    rw [map_sub,LinearEquiv.symm_apply_apply]
  have hx := H.maps_grid (H.subgroup.inv_mem hg) hd
  rw [hu] at hx
  have hxe : e • (x - planeLevelVector σ b) = x - planeLevelVector σ b := by
    rw [← hu,← map_smul,hf]
  obtain ⟨t,ht,hi⟩ := he x.2.1 hx.2.1 (congrArg (fun z : V => z.2.1) hxe)
  have hn : Q x x = -(b + σ b) := ((g⁻¹).property v v).trans hq
  obtain ⟨k,hk,hkx⟩ := H.lift hc hb x hx hn t ht hi
  refine ⟨g*k,H.subgroup.mul_mem hg hk,?_⟩
  change g.val (k.val (planeLevelVector σ b)) = v
  change k.val (planeLevelVector σ b) = x at hkx
  rw [hkx]; exact g.val.apply_symm_apply v

end IsPlaneCongruenceLevel
end Langlands.Global.WeilSiegel
