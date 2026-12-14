import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace Filter
open scoped InnerProductSpace RestrictedProduct

namespace OutsideLevel

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  {H : Type} [Group H] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : (Πʳ i, [G i, K i]) →* (E →L[ℂ] E)) (σ : H →* (E →L[ℂ] E))
  (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hs : ∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ) (hc : ∀ h g, Commute (σ h) (π g))
  (hi : ∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ g, ∀ x ∈ N, π g x ∈ N) →
    (∀ h, ∀ x ∈ N, σ h x ∈ N) → N = ⊥ ∨ N = ⊤)

local notation "B" => (Πʳ i, [G i, K i])
local notation "e" => RestrictedProduct.mulSingleMonoidHom K
local notation "τ" => fun i => π.comp (RestrictedProduct.mulSingleMonoidHom K i)
local notation "M" => fun i => fixedSpace ((τ) i) (K i)
local notation "W" => fun S => fixedSpace π (kpOutsideLevel K S)

private theorem single_commute (i : ι) (g : G i) (z : B) (hz : z i = 1) :
    Commute z (e i g) := by
  apply RestrictedProduct.ext
  intro j
  change z j * RestrictedProduct.mulSingle K i g j = RestrictedProduct.mulSingle K i g j * z j
  by_cases h : j = i
  · subst j; simp [hz]
  · rw [RestrictedProduct.mulSingle_eq_of_ne K g h, mul_one, one_mul]

omit [CompleteSpace E] in
private theorem selected_preserves (S : Set ι) (i : ι) (hi : i ∈ S) (g : G i) :
    ∀ x ∈ (W) S, (τ) i g x ∈ (W) S := by
  intro x hx
  refine mem_fixedSpace.mpr fun k hk => ?_
  have he := (single_commute K i g k (hk.2 i hi)).map π
  change π k (π (e i g) x) = π (e i g) x
  rw [show π k (π (e i g) x) = π (e i g) (π k x) from DFunLike.congr_fun he.eq _,
    mem_fixedSpace.mp hx k hk]

include hu in
private theorem away_commutes (i : ι) (z : B) (hz : z i = 1) (x : E) :
    ((M) i).starProjection (π z x) = π z (((M) i).starProjection x) := by
  apply starProjection_commute π hu
  · exact fun _ hx => mem_fixedSpace_of_commute (fun g => ((single_commute K i g z hz).map π).eq) hx
  · exact fun _ hx => mem_fixedSpace_of_commute
      (fun g => ((single_commute K i g z⁻¹ (by simp [hz])).map π).eq) hx

include hu hs hc hi in
private theorem local_detects (i : ι) (hm : (M) i ≠ ⊥) (x : E) (hx : x ≠ 0) :
    ∃ g : G i, ((M) i).starProjection ((τ) i g x) ≠ 0 := by
  let P := ((M) i).starProjection
  let N := ⨅ g, LinearMap.ker (P ∘L (τ) i g).toLinearMap
  have hn (y : E) : y ∈ N ↔ ∀ g, P ((τ) i g y) = 0 := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
  have hclosed : IsClosed (N : Set E) := by
    simp only [N, Submodule.coe_iInf]
    exact isClosed_iInter fun g => (P ∘L (τ) i g).isClosed_ker
  have hp : ∀ a, ∀ y ∈ N, π a y ∈ N := by
    intro a y hy
    refine (hn _).mpr fun g => ?_
    let z := a * (e i (a i))⁻¹
    have hz : z i = 1 := by simp [z]
    have he : e i g * a = z * e i (g * a i) := by
      rw [map_mul, ← mul_assoc, (single_commute K i g z hz).eq, mul_assoc]
      simp [z]
    change P ((π (e i g) * π a) y) = 0
    rw [← map_mul, he, map_mul, mul_apply_eq_comp]
    exact (away_commutes K π hu i z hz _).trans (by
      change π z (P ((τ) i (g * a i) y)) = 0
      rw [(hn _).mp hy, map_zero])
  have hσ : ∀ h, ∀ y ∈ N, σ h y ∈ N := by
    intro h y hy
    refine (hn _).mpr fun g => ?_
    have hinv (a : H) : ∀ t ∈ (M) i, σ a t ∈ (M) i := fun _ ht =>
      mem_fixedSpace_of_commute (fun b => (hc a (e i b)).eq) ht
    have he : (τ) i g (σ h y) = σ h ((τ) i g y) := DFunLike.congr_fun (hc h (e i g)).eq.symm _
    rw [he]
    exact (starProjection_commute σ hs _ h (hinv h) (hinv h⁻¹) _).trans (by
      change σ h (P ((τ) i g y)) = 0
      rw [(hn _).mp hy, map_zero])
  by_contra! h
  have hxN := (hn x).mpr h
  rcases hi N hclosed hp hσ with hb | ht
  · rw [hb, Submodule.mem_bot] at hxN
    exact hx hxN
  · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hm
    have hh := (hn y).mp (by rw [ht]; trivial) 1
    rw [map_one, one_apply_eq_self, show P y = y from Submodule.starProjection_eq_self_iff.mpr hy] at hh
    exact hy0 hh

include hu hs hc hi in
private theorem add_condition (S : Set ι) (i : ι) (hm : (M) i ≠ ⊥)
    (h : (W) (insert i S) ≠ ⊥) : (W) S ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨g, hg⟩ := local_detects K π σ hu hs hc hi i hm x hx0
  let y := (τ) i g x
  have hy : y ∈ (W) (insert i S) := selected_preserves K π _ i (Set.mem_insert _ _) g x hx
  let u := ((M) i).starProjection y
  have hu' : u ∈ (M) i := (((M) i).orthogonalProjectionOnto y).property
  refine (Submodule.ne_bot_iff _).mpr ⟨u, mem_fixedSpace.mpr ?_, hg⟩
  intro k hk
  let z := (e i (k i))⁻¹ * k
  have hz : z i = 1 := by simp [z]
  have hz' : z ∈ kpOutsideLevel K (insert i S) := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst j; rw [hz]; exact (K i).one_mem
      · simpa [z, RestrictedProduct.mulSingle_eq_of_ne K _ hj] using hk.1 j
    · intro j hj
      by_cases hji : j = i
      · subst j; exact hz
      · simpa [z, RestrictedProduct.mulSingle_eq_of_ne K _ hji] using
          hk.2 j ((Set.mem_insert_iff.mp hj).resolve_left hji)
  have hzu : π z u = u := (away_commutes K π hu i z hz y).symm.trans
    (congrArg _ (mem_fixedSpace.mp hy z hz'))
  have he : k = e i (k i) * z := by simp [z]
  conv_lhs => rw [he, map_mul, mul_apply_eq_comp, hzu]
  exact mem_fixedSpace.mp hu' (k i) (hk.1 i)

include hu hs hc hi in
private theorem nonzero (S : Set ι) (hm : ∀ i ∉ S, (M) i ≠ ⊥)
    (T : Finset ι) (h : (W) (S ∪ (T : Set ι)) ≠ ⊥) : (W) S ≠ ⊥ := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert i T _ ih =>
    apply ih
    rw [Finset.coe_insert, Set.union_insert] at h
    by_cases hS : i ∈ S
    · rwa [Set.insert_eq_of_mem (Set.mem_union_left _ hS)] at h
    · exact add_condition K π σ hu hs hc hi _ i (hm i hS) h

omit [CompleteSpace E] in
private theorem at_unselected (S : Set ι) (i : ι) (hi : i ∉ S) : (W) S ≤ (M) i := by
  intro x hx
  refine mem_fixedSpace.mpr fun k hk => mem_fixedSpace.mp hx (e i k) ⟨?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hk
    · simp [RestrictedProduct.mulSingle_eq_of_ne K k hj]
  · intro j hj
    exact RestrictedProduct.mulSingle_eq_of_ne K k (show j ≠ i by rintro rfl; contradiction)

include hu in
private theorem outside_scalar (S : Set ι) (ha : ∀ i ∉ S, ∀ g, ∃ c : ℂ,
    heckeOp ((τ) i) (K i) g = c • 1) (z : B) (hz : ∀ i ∈ S, z i = 1) :
    ∃ c : ℂ, heckeOp π (kpOutsideLevel K S) z = c • 1 := by
  let L := kpOutsideLevel K S
  have aux (T : Finset ι) (x : B) (hx : ∀ i ∈ S, x i = 1) (hT : ∀ i ∉ T, x i ∈ K i) :
      ∃ c : ℂ, heckeOp π L x = c • 1 := by
    induction T using Finset.induction_on generalizing x with
    | empty =>
      have hx' : x ∈ L := ⟨fun i => hT i (by simp), hx⟩
      refine ⟨1, ?_⟩
      rw [one_smul]
      ext1 v
      rw [heckeOp_apply, mem_fixedSpace.mp v.property x hx', proj_coe]; rfl
    | @insert i T _ ih =>
      by_cases hi : i ∈ S
      · apply ih x hx
        intro j hj
        by_cases h : j = i
        · subst j; rw [hx i hi]; exact (K i).one_mem
        · exact hT j (by simp [h, hj])
      let y := x * (e i (x i))⁻¹
      have hy : y i = 1 := by simp [y]
      have hys : ∀ j ∈ S, y j = 1 := by
        intro j hj
        have h : j ≠ i := by rintro rfl; contradiction
        simp [y, RestrictedProduct.mulSingle_eq_of_ne K _ h, hx j hj]
      have hyT : ∀ j ∉ T, y j ∈ K j := by
        intro j hj
        by_cases h : j = i
        · subst j; rw [hy]; exact (K i).one_mem
        · simpa [y, RestrictedProduct.mulSingle_eq_of_ne K _ h] using hT j (by simp [h, hj])
      obtain ⟨a, hay⟩ := ih y hys hyT
      obtain ⟨b, hb⟩ := ha i hi (x i)
      refine ⟨b * a, ?_⟩
      have he : heckeOp π L x = b • heckeOp π L y := by
        ext1 v
        apply ext_inner_left ℂ
        intro w
        have hw : π y⁻¹ w ∈ (M) i := mem_fixedSpace_of_commute
          (fun g => ((single_commute K i g y⁻¹ (by simp [hy])).map π).eq)
          (at_unselected K π S i hi w.property)
        let t : (M) i := ⟨v, at_unselected K π S i hi v.property⟩
        let u : (M) i := ⟨_, hw⟩
        have hpair : ⟪u.val, π (e i (x i)) v⟫_ℂ = b * ⟪u.val, v.val⟫_ℂ := by
          have h := congrArg (fun A : (M) i →L[ℂ] (M) i => ⟪u, A t⟫_ℂ) hb
          simp only [heckeOp_apply, proj, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
            smul_apply, one_apply_eq_self, inner_smul_right] at h
          exact h
        have hv : π x v = π y (π (e i (x i)) v) := by
          change π x v = (π y * π (e i (x i))) v
          rw [← map_mul, show y * e i (x i) = x by simp [y]]
        have hinner (r : E) : ⟪w.val, π y r⟫_ℂ = ⟪u.val, r⟫_ℂ := by
          change _ = ⟪π y⁻¹ w, r⟫_ℂ
          rw [inner_map_left hu, inv_inv]
        rw [heckeOp_apply, smul_apply, heckeOp_apply, inner_smul_right, hv]
        simp only [proj, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hinner]
        exact hpair
      rw [he, hay, smul_smul]
  exact aux (eventually_cofinite.mp z.eventually).toFinset z hz fun i h => by
    by_contra hn
    exact h ((eventually_cofinite.mp z.eventually).mem_toFinset.mpr hn)

private theorem split_list {V : Type} (v : V ↪ ι) (l : List V) (hl : l.Nodup) (x : B) :
    ∃ z : B, (∀ w ∈ l, z (v w) = 1) ∧
      x = (l.map fun w => e (v w) (x (v w))).prod * z := by
  induction l with
  | nil => exact ⟨x, by simp⟩
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨z, hz, he⟩ := ih hl
    let b := e (v w) (x (v w))
    let t := (l.map fun i => e (v i) (x (v i))).prod
    have ht : t (v w) = 1 := by
      unfold t
      clear * - hw
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.mem_cons, not_or] at hw
        rw [List.map_cons, List.prod_cons]
        change RestrictedProduct.mulSingle K (v i) (x (v i)) (v w) * _ = 1
        rw [RestrictedProduct.mulSingle_eq_of_ne K _ (v.injective.ne hw.1), one_mul]
        exact ih hw.2
    have hx : x (v w) = z (v w) := by
      have h := congrArg (fun a : B => a (v w)) he
      change x (v w) = t (v w) * z (v w) at h
      rwa [ht, one_mul] at h
    refine ⟨b⁻¹ * z, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [b, hx]
      · have h : v i ≠ v w := v.injective.ne (by rintro rfl; contradiction)
        simp [b, RestrictedProduct.mulSingle_eq_of_ne K _ h, hz i hi]
    · rw [List.map_cons, List.prod_cons]
      change x = b * t * (b⁻¹ * z)
      have hbt : Commute t b := single_commute K _ _ t ht
      rw [← hbt.eq, mul_assoc, mul_inv_cancel_left]
      exact he

end OutsideLevel

open OutsideLevel

set_option maxHeartbeats 850000 in
/-- The selected translations survive the outside projection, and all other
coordinates contribute only a scalar. -/
theorem kpOutsideLevelCompression : KPOutsideLevelCompressionStatement := by
  intro ι _ G _ K H _ E _ _ _ π σ hu hs hc hi ht V _ v e τ ha P
  let S := Set.range v
  let L := kpOutsideLevel K S
  let W := fixedSpace π L
  obtain ⟨T, ht⟩ := ht
  have hw : W ≠ ⊥ := by
    apply nonzero K π σ hu hs hc hi S (fun i h => (ha i h).1) T
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp ht
    exact (Submodule.ne_bot_iff _).mpr ⟨x, mem_fixedSpace.mpr (fun k hk =>
      mem_fixedSpace.mp hx k ⟨hk.1, fun i h => hk.2 i (.inr h)⟩), hx0⟩
  have he (w : V) (g : G (v w)) : Commute P (τ (v w) g) := by
    have hinv := selected_preserves K π S (v w) ⟨w, rfl⟩
    exact ContinuousLinearMap.ext (starProjection_commute (τ (v w)) (fun g => hu (e (v w) g))
      W g (hinv g) (hinv g⁻¹))
  refine ⟨?_, ?_, ?_, he, ?_⟩
  · intro hp
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hw
    have heq : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
    rw [hp, zero_apply] at heq
    exact hx0 heq.symm
  · ext1 x
    exact Submodule.starProjection_eq_self_iff.mpr (W.orthogonalProjectionOnto x).property
  · intro h
    have hinv (a : H) : ∀ t ∈ W, σ a t ∈ W := fun _ ht =>
      mem_fixedSpace_of_commute (fun g => (hc a g).eq) ht
    exact ContinuousLinearMap.ext (starProjection_commute σ hs W h (hinv h) (hinv h⁻¹))
  · intro x
    let l := (Finset.univ : Finset V).toList
    obtain ⟨z, hz, hx⟩ := split_list K v l (Finset.nodup_toList _) x
    have hz' : ∀ i ∈ S, z i = 1 := by
      rintro _ ⟨w, rfl⟩
      exact hz w (by simp [l])
    obtain ⟨c, h⟩ := outside_scalar K π hu S (fun i hi => (ha i hi).2) z hz'
    have hpz : P * π z * P = c • P := by
      ext1 t
      exact congrArg Subtype.val (DFunLike.congr_fun h (W.orthogonalProjectionOnto t))
    let A := (l.map fun w => τ (v w) (x (v w))).prod
    have hpa : Commute P A := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
      exact he _ _
    have hpx : π x = A * π z := by
      conv_lhs => rw [hx, map_mul, map_list_prod, List.map_map]
      rfl
    refine ⟨c, ?_⟩
    change P * π x * P = c • (A * P)
    rw [hpx, ← mul_assoc, hpa.eq, mul_assoc A P, mul_assoc A, hpz, mul_smul_comm]

end Langlands.KazhdanPatterson
