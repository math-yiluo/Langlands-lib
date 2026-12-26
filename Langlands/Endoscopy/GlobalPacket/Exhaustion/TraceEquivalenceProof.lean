import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceEquivalence
import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # Unitary intertwining by a maximal graph -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v
namespace TraceEquivalence

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private abbrev Pair (H : Type u) (K : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  (H →L[ℂ] H) × (K →L[ℂ] K)

private def act (a : Pair H K) (z : H × K) : H × K := (a.1 z.1, a.2 z.2)

private def Same (z w : H × K) := inner ℂ z.1 w.1 = inner ℂ z.2 w.2

private theorem Same.flip {z w : H × K} (h : Same z w) : Same w z := by
  unfold Same at *
  rw [← inner_conj_symm, h, inner_conj_symm]

private theorem Same.norm {z : H × K} (h : Same z z) : ‖z.1‖ = ‖z.2‖ := by
  unfold Same at h
  rw [← Real.sqrt_sq (norm_nonneg z.1), ← Real.sqrt_sq (norm_nonneg z.2),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]

variable [CompleteSpace H] [CompleteSpace K]
  {A : NonUnitalStarSubalgebra ℂ (Pair H K)} {s : Set (H × K)}

private structure Graph (A : NonUnitalStarSubalgebra ℂ (Pair H K)) (s : Set (H × K)) : Prop where
  inner : ∀ z ∈ s, ∀ w ∈ s, Same z w
  stable : ∀ a ∈ A, ∀ z ∈ s, act a z ∈ s

private theorem Graph.span (h : Graph A s) : Graph A (Submodule.span ℂ s : Set (H × K)) := by
  have one (w : H × K) (hw : ∀ z ∈ s, Same z w) :
      ∀ z ∈ Submodule.span ℂ s, Same z w := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hw z hz
    | zero => simp [Same]
    | add z y _ _ hz hy => simp only [Same, Prod.fst_add, Prod.snd_add, inner_add_left];
                             exact congrArg₂ (· + ·) hz hy
    | smul c z _ hz => simp only [Same, Prod.smul_fst, Prod.smul_snd, inner_smul_left];
                         exact congrArg (_ * ·) hz
  constructor
  · intro z hz w hw
    exact (one z (fun t ht => one t (fun y hy => h.inner y hy t ht) z hz |>.flip) w hw).flip
  · intro a ha z hz
    change z ∈ Submodule.span ℂ s at hz
    change act a z ∈ Submodule.span ℂ s
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (h.stable a ha z hz)
    | zero => rw [show act a 0 = 0 by ext <;> simp [act]]; exact Submodule.zero_mem _
    | add z y _ _ hz hy =>
        rw [show act a (z + y) = act a z + act a y by ext <;> simp [act]]
        exact Submodule.add_mem _ hz hy
    | smul c z _ hz =>
        rw [show act a (c • z) = c • act a z by ext <;> simp [act]]
        exact Submodule.smul_mem _ c hz

private theorem Graph.close (h : Graph A s) : Graph A (closure s) := by
  have one (w : H × K) (hw : ∀ z ∈ s, Same z w) : ∀ z ∈ closure s, Same z w := by
    have hc : IsClosed {z | Same z w} := isClosed_eq
      (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
    exact fun _ hz => closure_minimal (t := {z | Same z w}) (fun z hz => hw z hz) hc hz
  constructor
  · intro z hz w hw
    exact (one z (fun t ht => (one t (fun y hy => h.inner y hy t ht) z hz).flip) w hw).flip
  · intro a ha z hz
    have hc : Continuous (act a) := (a.1.continuous.comp continuous_fst).prodMk
      (a.2.continuous.comp continuous_snd)
    exact (Set.MapsTo.closure (show Set.MapsTo (act a) s s from fun t ht => h.stable a ha t ht)
      hc) hz

private theorem maximal_graph (A : NonUnitalStarSubalgebra ℂ (Pair H K)) :
    ∃ S : Submodule ℂ (H × K), IsClosed (S : Set (H × K)) ∧ Maximal (Graph A) (S : Set (H × K)) := by
  have hm : ∃ s, Maximal (Graph A) s := by
    apply zorn_subset {s | Graph A s}
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    constructor
    · intro z hz w hw
      obtain ⟨s, hs, hz⟩ := Set.mem_sUnion.mp hz
      obtain ⟨t, ht, hw⟩ := Set.mem_sUnion.mp hw
      obtain ⟨r, hr, hsr, htr⟩ := hchain.directedOn s hs t ht
      exact (show Graph A r from hc hr).inner z (hsr hz) w (htr hw)
    · intro a ha z hz
      obtain ⟨s, hs, hz⟩ := Set.mem_sUnion.mp hz
      exact Set.mem_sUnion.mpr ⟨s, hs, (show Graph A s from hc hs).stable a ha z hz⟩
  obtain ⟨s, hs⟩ := hm
  have he : (Submodule.span ℂ s : Set (H × K)) = s := Set.Subset.antisymm
    (hs.2 hs.1.span Submodule.subset_span) Submodule.subset_span
  refine ⟨Submodule.span ℂ s, ?_⟩
  rw [he]
  exact ⟨isClosed_of_closure_subset (hs.2 hs.1.close subset_closure), hs⟩

private def On (M : Submodule ℂ H) (a : H →L[ℂ] H) (b : M →L[ℂ] M) : Prop :=
  ∀ x : M, (b x : H) = a x

variable {M : Submodule ℂ H} {N : Submodule ℂ K}

omit [CompleteSpace H] in
private theorem On.mul {a b : H →L[ℂ] H} {r s : M →L[ℂ] M}
    (h : On M a r) (k : On M b s) : On M (a * b) (r * s) := by
  intro x
  change (r (s x) : H) = a (b x)
  rw [h, k]

private theorem On.adj [CompleteSpace M] {a : H →L[ℂ] H} {r : M →L[ℂ] M}
    (h : On M a r) (ha : ∀ x : M, star a x ∈ M) : On M (star a) (star r) := by
  intro x
  suffices star r x = (⟨star a x, ha x⟩ : M) from congrArg Subtype.val this
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (ContinuousLinearMap.adjoint r x) =
    inner ℂ (y : H) (ContinuousLinearMap.adjoint a x)
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (r y : H) (x : H) = _
  rw [h]

private def Invariant (A : NonUnitalStarSubalgebra ℂ (Pair H K)) (M : Submodule ℂ H)
    (N : Submodule ℂ K) := ∀ a ∈ A, (∀ x : M, a.1 x ∈ M) ∧ (∀ y : N, a.2 y ∈ N)

private theorem Invariant.orth (h : Invariant A M N) : Invariant A Mᗮ Nᗮ := by
  intro a ha
  have hs := h _ (A.star_mem' ha)
  constructor
  · intro x
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (M.mem_orthogonal _).mp x.property _ (hs.1 ⟨u, hu⟩)
  · intro y
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (N.mem_orthogonal _).mp y.property _ (hs.2 ⟨u, hu⟩)

private def restricted [CompleteSpace M] [CompleteSpace N] (h : Invariant A M N) :
    NonUnitalStarSubalgebra ℂ (Pair M N) where
  carrier := {r | ∃ a ∈ A, On M a.1 r.1 ∧ On N a.2 r.2}
  zero_mem' := ⟨0, A.zero_mem, fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro r s ⟨a, ha, hr, hr'⟩ ⟨b, hb, hs, hs'⟩
    refine ⟨a + b, A.add_mem ha hb, fun x => ?_, fun y => ?_⟩
    · exact congrArg₂ (· + ·) (hr x) (hs x)
    · exact congrArg₂ (· + ·) (hr' y) (hs' y)
  smul_mem' := by
    rintro z r ⟨a, ha, hr, hr'⟩
    exact ⟨z • a, A.toSubmodule.smul_mem z ha, fun x => congrArg (z • ·) (hr x),
      fun y => congrArg (z • ·) (hr' y)⟩
  mul_mem' := by
    rintro r s ⟨a, ha, hr, hr'⟩ ⟨b, hb, hs, hs'⟩
    exact ⟨a * b, A.mul_mem ha hb, hr.mul hs, hr'.mul hs'⟩
  star_mem' := by
    rintro r ⟨a, ha, hr, hr'⟩
    have hs := h _ (A.star_mem' ha)
    exact ⟨star a, A.star_mem' ha, hr.adj hs.1, hr'.adj hs.2⟩

variable {S : Submodule ℂ (H × K)}

private def left (h : Graph A (S : Set (H × K))) : S →ₗᵢ[ℂ] H where
  toLinearMap := (LinearMap.fst ℂ H K).comp S.subtype
  norm_map' x := by
    change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [(h.inner _ x.property _ x.property).norm, max_self]

private def right (h : Graph A (S : Set (H × K))) : S →ₗᵢ[ℂ] K where
  toLinearMap := (LinearMap.snd ℂ H K).comp S.subtype
  norm_map' x := by
    change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [(h.inner _ x.property _ x.property).norm, max_self]

private theorem inv (h : Graph A (S : Set (H × K))) :
    Invariant A (left h).range (right h).range := by
  intro a ha
  constructor
  · rintro ⟨_, ⟨z, rfl⟩⟩
    exact ⟨⟨_, h.stable _ ha _ z.property⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩⟩
    exact ⟨⟨_, h.stable _ ha _ z.property⟩, rfl⟩

private def EqualTraces (A : NonUnitalStarSubalgebra ℂ (Pair H K)) : Prop :=
  ∀ a ∈ A, IsTraceClass a.1 ∧ IsTraceClass a.2 ∧ operatorTrace a.1 = operatorTrace a.2

private theorem matched_trace (h : Graph A (S : Set (H × K)))
    [CompleteSpace (left h).range] [CompleteSpace (right h).range]
    {a : Pair H K} (ha : a ∈ A)
    (ht : IsTraceClass (orthogonalCompression (left h).range a.1)) :
    operatorTrace (orthogonalCompression (left h).range a.1) =
      operatorTrace (orthogonalCompression (right h).range a.2) := by
  let L := (left h).equivRange
  let R := (right h).equivRange
  let e := L.symm.trans R
  let T := orthogonalCompression (left h).range a.1
  have he (z : S) : e (L z) = R z := by simp [e]
  have hi : isometryConj e T = orthogonalCompression (right h).range a.2 := by
    ext y
    obtain ⟨z, rfl⟩ := R.surjective y
    let w : S := ⟨_, h.stable a ha _ z.property⟩
    have ht' : T (L z) = L w := by
      apply Subtype.ext
      exact subtype_orthogonalCompression_apply _ _ (inv h a ha).1 (L z)
    rw [← he, isometryConj_apply, ht', he, he]
    exact (subtype_orthogonalCompression_apply _ _ (inv h a ha).2 (R z)).symm
  rw [← hi]
  exact (operatorTrace_isometryConj e T ht).symm

private theorem trace_complement (h : Graph A (S : Set (H × K)))
    [CompleteSpace (left h).range] [CompleteSpace (right h).range]
    (ht : EqualTraces A) : EqualTraces (restricted (inv h).orth) := by
  rintro b ⟨a, ha, hb, hb'⟩
  obtain ⟨hx, hy, he⟩ := ht a ha
  obtain ⟨ht₁, hc₁, hs₁⟩ := operatorTrace_orthogonalCompression_add (left h).range _ hx
  obtain ⟨_, hc₂, hs₂⟩ := operatorTrace_orthogonalCompression_add (right h).range _ hy
  have hm := (inv h).orth a ha
  have e₁ : b.1 = orthogonalCompression (left h).rangeᗮ a.1 :=
    ContinuousLinearMap.ext fun x => Subtype.ext ((hb x).trans
      (subtype_orthogonalCompression_apply _ _ hm.1 x).symm)
  have e₂ : b.2 = orthogonalCompression (right h).rangeᗮ a.2 :=
    ContinuousLinearMap.ext fun x => Subtype.ext ((hb' x).trans
      (subtype_orthogonalCompression_apply _ _ hm.2 x).symm)
  rw [e₁, e₂]
  rw [hs₁, hs₂, matched_trace h ha ht₁] at he
  exact ⟨hc₁, hc₂, add_left_cancel he⟩

private def orbit (A : NonUnitalStarSubalgebra ℂ (Pair H K)) (z : H × K) :=
  {w | w = z ∨ ∃ a ∈ A, w = act a z}

private theorem orbit_graph {z : H × K} (hz : Same z z)
    (hv : ∀ a ∈ A, Same z (act a z)) : Graph A (orbit A z) := by
  constructor
  · rintro w (rfl | ⟨a, ha, rfl⟩) v (rfl | ⟨b, hb, rfl⟩)
    · exact hz
    · exact hv _ hb
    · exact (hv _ ha).flip
    · change inner ℂ (a.1 z.1) (b.1 z.1) = inner ℂ (a.2 z.2) (b.2 z.2)
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
      exact hv _ (A.mul_mem (A.star_mem' ha) hb)
  · rintro a ha w (rfl | ⟨b, hb, rfl⟩)
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a * b, A.mul_mem ha hb, rfl⟩

private theorem union_graph {t : Set (H × K)} (h : Graph A s) (k : Graph A t)
    (hcross : ∀ z ∈ s, ∀ w ∈ t, Same z w) : Graph A (s ∪ t) := by
  constructor
  · rintro z (hz | hz) w (hw | hw)
    · exact h.inner z hz w hw
    · exact hcross z hz w hw
    · exact (hcross w hw z hz).flip
    · exact k.inner z hz w hw
  · rintro a ha z (hz | hz)
    · exact Or.inl (h.stable a ha z hz)
    · exact Or.inr (k.stable a ha z hz)

private theorem no_extension (h : Graph A (S : Set (H × K)))
    (hmax : Maximal (Graph A) (S : Set (H × K)))
    (x : (left h).rangeᗮ) (y : (right h).rangeᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hv : ∀ b ∈ restricted (inv h).orth, inner ℂ x (b.1 x) = inner ℂ y (b.2 y)) : False := by
  let z : H × K := (x, y)
  have hz : Same z z := by
    change inner ℂ x x = inner ℂ y y
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx, hy]
  have hstate : ∀ a ∈ A, Same z (act a z) := by
    intro a ha
    have hi := (inv h).orth a ha
    let b : Pair (left h).rangeᗮ (right h).rangeᗮ :=
      (orthogonalCompression _ a.1, orthogonalCompression _ a.2)
    have hl : On (left h).rangeᗮ a.1 b.1 := subtype_orthogonalCompression_apply _ _ hi.1
    have hr : On (right h).rangeᗮ a.2 b.2 := subtype_orthogonalCompression_apply _ _ hi.2
    have he : inner ℂ (x : H) (b.1 x : H) = inner ℂ (y : K) (b.2 y : K) :=
      hv b ⟨a, ha, hl, hr⟩
    rw [hl, hr] at he
    exact he
  have hcross (p : H × K) (hp : p ∈ S) (w : H × K) (hw : w ∈ orbit A z) : Same p w := by
    have hm : w.1 ∈ (left h).rangeᗮ ∧ w.2 ∈ (right h).rangeᗮ := by
      rcases hw with rfl | ⟨a, ha, rfl⟩
      · exact ⟨x.property, y.property⟩
      exact ⟨((inv h).orth a ha).1 x, ((inv h).orth a ha).2 y⟩
    exact (((left h).range.mem_orthogonal _).mp hm.1 p.1 ⟨⟨p,hp⟩, rfl⟩).trans
      ((((right h).range.mem_orthogonal _).mp hm.2 p.2 ⟨⟨p,hp⟩, rfl⟩).symm)
  have h' := union_graph h (orbit_graph hz hstate) hcross
  have hzS : z ∈ S := hmax.2 h' Set.subset_union_left (show z ∈ _ ∪ orbit A z from Or.inr (Or.inl rfl))
  have hx0 : inner ℂ x x = 0 := ((left h).range.mem_orthogonal _).mp x.property x ⟨⟨z, hzS⟩, rfl⟩
  simp [inner_self_eq_norm_sq_to_K, hx] at hx0

private theorem full (hm : TraceMatchStatement.{u,v}) (ht : EqualTraces A)
    (hl : ∀ x : H, (∀ a ∈ A, a.1 x = 0) → x = 0)
    (hr : ∀ y : K, (∀ a ∈ A, a.2 y = 0) → y = 0)
    (h : Graph A (S : Set (H × K))) (hc : IsClosed (S : Set (H × K)))
    (hmax : Maximal (Graph A) (S : Set (H × K))) :
    Function.Surjective (left h) ∧ Function.Surjective (right h) := by
  have hs : CompleteSpace S := hc.completeSpace_coe
  have hL : CompleteSpace (left h).range :=
    (left h).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hR : CompleteSpace (right h).range :=
    (right h).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hzero (b) (hb : b ∈ restricted (inv h).orth) : b = 0 := by
    by_contra hn
    obtain ⟨x, y, hx, hy, hv⟩ := hm _ _ _ (trace_complement h ht) ⟨b, hb, hn⟩
    exact no_extension h hmax x y hx hy hv
  have vanish (a) (ha : a ∈ A) :
      (∀ x : (left h).rangeᗮ, a.1 x = 0) ∧ (∀ y : (right h).rangeᗮ, a.2 y = 0) := by
    have hi := (inv h).orth a ha
    let b : Pair (left h).rangeᗮ (right h).rangeᗮ :=
      (orthogonalCompression _ a.1, orthogonalCompression _ a.2)
    have h₁ : On (left h).rangeᗮ a.1 b.1 := subtype_orthogonalCompression_apply _ _ hi.1
    have h₂ : On (right h).rangeᗮ a.2 b.2 := subtype_orthogonalCompression_apply _ _ hi.2
    have he := hzero b ⟨a, ha, h₁, h₂⟩
    rw [he] at h₁ h₂
    exact ⟨fun x => (h₁ x).symm, fun y => (h₂ y).symm⟩
  have hl' : (left h).range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    exact fun x hx => (Submodule.mem_bot ℂ).mpr (hl x fun a ha => (vanish a ha).1 ⟨x, hx⟩)
  have hr' : (right h).range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    exact fun y hy => (Submodule.mem_bot ℂ).mpr (hr y fun a ha => (vanish a ha).2 ⟨y, hy⟩)
  exact ⟨fun x => show x ∈ (left h).range by rw [hl']; trivial,
    fun y => show y ∈ (right h).range by rw [hr']; trivial⟩

end TraceEquivalence
open TraceEquivalence

/-- Extend a maximal invariant isometric relation by matched vector states
on the orthogonal complements until both projections are surjective. -/
theorem traceEquivalence : TraceEquivalenceStatement.{u,v} := by
  intro hm H K _ _ _ _ _ _ A ht hl hr
  obtain ⟨S, hc, hmax⟩ := maximal_graph A
  have h := hmax.1
  obtain ⟨hL, hR⟩ := full hm ht hl hr h hc hmax
  let L := LinearIsometryEquiv.ofSurjective (left h) hL
  let R := LinearIsometryEquiv.ofSurjective (right h) hR
  let e := L.symm.trans R
  have he (z : S) : e (L z) = R z := by simp [e]
  refine ⟨e, fun a ha x => ?_⟩
  obtain ⟨z, rfl⟩ := L.surjective x
  rw [he]
  exact he ⟨_, h.stable a ha _ z.property⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
