import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.Group.LeftQuotient
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases

/-! # Continuous representatives for open coset projections -/

noncomputable section

open Filter Topology Set

namespace Langlands.Endoscopy.GenericIntertwining

/-- An open projection whose fibers are preserved by simultaneous right translation.
The target may be presented using a larger group than the source. -/
structure CosetProjection {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (q : G → X) : Prop where
  continuous : Continuous q
  isOpenMap : IsOpenMap q
  surjective : Function.Surjective q
  translate : ∀ {g h}, q g = q h → ∀ k, q (g * k) = q (h * k)

namespace CosetProjection

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    {q : G → X} (h : CosetProjection q)

private def Near (q : G → X) (U : OpenSubgroup G) (a : G) (x : X) : Prop :=
  ∃ k ∈ U, q (a * k) = x

include h in
private theorem near_iff (U : OpenSubgroup G) (a g k : G) (hk : k ∈ U) :
    Near q U a (q (g * k)) ↔ Near q U a (q g) := by
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨l * k⁻¹, U.mul_mem hl (U.inv_mem hk), ?_⟩
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.translate he k⁻¹
  · rintro ⟨l, hl, he⟩
    refine ⟨l * k, U.mul_mem hl hk, ?_⟩
    rw [← mul_assoc]
    exact h.translate he k

private structure Approx (q : G → X) (U : OpenSubgroup G) where
  f : X → G
  near : ∀ x, Near q U (f x) x
  stable : ∀ g k, k ∈ U → f (q (g * k)) = f (q g)

private theorem pick_eq {Y : Type*} {p r : Y → Prop} (hp : ∃ g, p g) (hr : ∃ g, r g)
    (he : ∀ g, p g ↔ r g) : hp.choose = hr.choose := by
  have : p = r := funext fun g => propext (he g)
  subst r
  rfl

include h in
private theorem start (K : OpenSubgroup G) :
    ∃ t : Approx q K, ∀ x ∈ q '' (K : Set G), t.f x = 1 := by
  classical
  have ex (x : X) : ∃ a, Near q K a x ∧ (Near q K 1 x → a = 1) := by
    by_cases hx : Near q K 1 x
    · exact ⟨1, hx, fun _ => rfl⟩
    obtain ⟨a, rfl⟩ := h.surjective x
    exact ⟨a, ⟨1, K.one_mem, by rw [mul_one]⟩, fun ha => (hx ha).elim⟩
  refine ⟨⟨fun x => (ex x).choose, fun x => (ex x).choose_spec.1, ?_⟩, ?_⟩
  · intro g k hk
    apply pick_eq
    intro a
    rw [h.near_iff K a g k hk, h.near_iff K 1 g k hk]
  · rintro _ ⟨g, hg, rfl⟩
    exact (ex _).choose_spec.2 ⟨g, hg, by rw [one_mul]⟩

include h in
private theorem refine_approx {U V : OpenSubgroup G} (hVU : V ≤ U) (t : Approx q U) :
    ∃ r : Approx q V, ∀ x, (t.f x)⁻¹ * r.f x ∈ U := by
  have ex (x : X) : ∃ a, (t.f x)⁻¹ * a ∈ U ∧ Near q V a x := by
    obtain ⟨k, hk, he⟩ := t.near x
    exact ⟨t.f x * k, by rwa [inv_mul_cancel_left], 1, V.one_mem, by rwa [mul_one]⟩
  refine ⟨⟨fun x => (ex x).choose, fun x => (ex x).choose_spec.2, ?_⟩,
    fun x => (ex x).choose_spec.1⟩
  intro g k hk
  apply pick_eq
  intro a
  rw [t.stable g k (hVU hk), h.near_iff V a g k hk]

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [FirstCountableTopology G] [T2Space X]

include h in
/-- Continuous representatives, chosen in the designated open subgroup on its image. -/
theorem exists_section (K : OpenSubgroup G) :
    ∃ s : X → G, Continuous s ∧ Function.RightInverse s q ∧
      ∀ x ∈ q '' (K : Set G), s x ∈ K := by
  have basis : (𝓝 (1 : G)).HasBasis
      (fun U : OpenSubgroup G => IsCompact (U : Set G) ∧ U ≤ K) (fun U => (U : Set G)) := by
    constructor
    intro A
    constructor
    · intro hA
      obtain ⟨U, hU, hsub⟩ := compactOpenSubgroupBasis G _ (inter_mem hA K.mem_nhds_one)
      exact ⟨U, ⟨hU, fun _ hg => (hsub hg).2⟩, fun _ hg => (hsub hg).1⟩
    · rintro ⟨U, _, hUA⟩
      exact mem_of_superset U.mem_nhds_one hUA
  obtain ⟨U, hu, hb⟩ := basis.exists_antitone_subbasis
  have hle (n : ℕ) : U (n+1) ≤ U n := hb.antitone (Nat.le_succ n)
  obtain ⟨t, ht⟩ := h.start K
  obtain ⟨t₀, ht₀⟩ := h.refine_approx (hu 0).2 t
  let f : ∀ n, Approx q (U n) := Nat.rec t₀ fun n r => (h.refine_approx (hle n) r).choose
  have hf (n : ℕ) (x : X) : ((f n).f x)⁻¹ * (f (n+1)).f x ∈ U n :=
    (h.refine_approx (hle n) (f n)).choose_spec x
  have ex (x : X) : ∃ g : G, q g = x ∧ ∀ n, ((f n).f x)⁻¹ * g ∈ U n := by
    let B (n : ℕ) : Set G := {g | q g = x ∧ ((f n).f x)⁻¹ * g ∈ U n}
    have dec (n : ℕ) : B (n+1) ⊆ B n := by
      intro g hg
      refine ⟨hg.1, ?_⟩
      have hmul := (U n).mul_mem (hf n x) (hle n hg.2)
      rw [mul_assoc, mul_inv_cancel_left] at hmul
      exact hmul
    have ne (n : ℕ) : (B n).Nonempty := by
      obtain ⟨k, hk, he⟩ := (f n).near x
      exact ⟨(f n).f x * k, he, by rwa [inv_mul_cancel_left]⟩
    have cl (n : ℕ) : IsClosed (B n) :=
      (isClosed_eq h.continuous continuous_const).inter
        ((U n).isClosed.preimage (continuous_const.mul continuous_id))
    have cp : IsCompact (B 0) := by
      apply ((hu 0).1.image (continuous_const.mul continuous_id :
        Continuous (fun k => (f 0).f x * k))).of_isClosed_subset (cl 0)
      intro g hg
      exact ⟨_, hg.2, mul_inv_cancel_left _ _⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B dec ne cp cl
    exact ⟨g, (mem_iInter.mp hg 0).1, fun n => (mem_iInter.mp hg n).2⟩
  choose s hs hnear using ex
  refine ⟨s, ?_, hs, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_def.mpr
    intro A hA
    have hm : (fun k => s x * k) ⁻¹' A ∈ 𝓝 (1 : G) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hA)
    obtain ⟨n, hn⟩ := hb.mem_iff.mp hm
    have ho := h.isOpenMap _ (isOpenMap_mul_left (s x) _ (U n).isOpen)
    refine mem_of_superset (ho.mem_nhds ⟨_, ⟨1, (U n).one_mem, rfl⟩, by simp [hs]⟩) ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have he := hnear (q (s x * k)) n
    rw [(f n).stable _ _ hk, hs] at he
    have hin := (U n).mul_mem ((U n).inv_mem (hnear x n)) he
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hin
    simpa only [mem_preimage, mul_inv_cancel_left] using hn hin
  · intro x hx
    have h₀ : (f 0).f x ∈ K := by
      have hm := ht₀ x
      rw [ht x hx, inv_one, one_mul] at hm
      exact hm
    have hmul := K.mul_mem h₀ ((hu 0).2 (hnear x 0))
    rw [mul_inv_cancel_left] at hmul
    exact hmul

end CosetProjection

open QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A subgroup meeting every left coset still gives an open projection.
Use the transitive action by inverse right translation. -/
theorem cosetProjection_restrict [LocallyCompactSpace G] (H L : Subgroup G)
    (hH : IsClosed (H : Set G)) [SigmaCompactSpace L]
    (hs : Function.Surjective (fun g : L => leftQuotientMap H (g : G))) :
    CosetProjection (fun g : L => leftQuotientMap H (g : G)) := by
  have hq := leftQuotient_isOpenQuotientMap H
  refine ⟨hq.continuous.comp continuous_subtype_val, ?_, hs, ?_⟩
  · let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
    let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
    let act : MulAction L (LeftQuotient H) :=
      { smul := fun g x => rightTranslate H (g : G)⁻¹ x
        one_smul := by
          intro x
          change rightTranslate H (1 : G)⁻¹ x = x
          simp
        mul_smul := by
          intro g k x
          change rightTranslate H ((g : G) * k)⁻¹ x =
            rightTranslate H (g : G)⁻¹ (rightTranslate H (k : G)⁻¹ x)
          rw [rightTranslate_mul, mul_inv_rev] }
    let cont : ContinuousSMul L (LeftQuotient H) := by
      constructor
      rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
      change Continuous (fun p : L × G => leftQuotientMap H (p.2 * (p.1 : G)⁻¹))
      exact hq.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv)
    let trans : MulAction.IsPretransitive L (LeftQuotient H) := by
      constructor
      intro x y
      obtain ⟨g, rfl⟩ := hs x
      obtain ⟨k, rfl⟩ := hs y
      refine ⟨k⁻¹ * g, ?_⟩
      change leftQuotientMap H ((g : G) * ((↑(k⁻¹ * g) : G))⁻¹) = leftQuotientMap H k
      simp
    have he : (fun g : L => leftQuotientMap H (g : G)) =
        (fun g : L => g • leftQuotientMap H 1) ∘ Inv.inv := by
      funext g
      change _ = leftQuotientMap H (1 * ((↑g⁻¹ : G))⁻¹)
      simp
    rw [he]
    exact (isOpenMap_smul_of_sigmaCompact _).comp (isOpenMap_inv L)
  · intro g k he t
    exact congrArg (rightTranslate H (t : G)) he

end Langlands.Endoscopy.GenericIntertwining
