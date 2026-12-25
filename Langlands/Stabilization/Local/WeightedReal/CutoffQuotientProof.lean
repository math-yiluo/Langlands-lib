import Langlands.Stabilization.Local.WeightedReal.CutoffQuotient
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof

/-! # Gluing representatives of compatible cutoff classes -/

noncomputable section

open Langlands.Analysis TopologicalSpace Set Function Topology
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A]

local notation "B" => ManifoldTestFunction 𝓘(ℝ, V) A

/-- A cutoff on one stage of an exhaustion, supported in the next stage. -/
private theorem exhaustion_cutoff [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A]
    [IsManifold 𝓘(ℝ, V) ∞ A] (C : CompactExhaustion A) (n : ℕ) :
    ∃ b : B, (∀ a ∈ C n, b.val a = 1) ∧ tsupport b.val ⊆ C (n+1) := by
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace V A
  obtain ⟨b, hb, -, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior (C.isCompact n).isClosed (C.subset_interior_succ n)
  have hbc : tsupport (fun y => (b y : ℂ)) ⊆ C (n+1) := by
    apply closure_minimal _ (C.isCompact _).isClosed
    intro y hy
    apply interior_subset
    rw [← hs]
    exact fun h => hy (by simp [show b y = 0 from h])
  refine ⟨⟨fun y => (b y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hb,
    (C.isCompact _).of_isClosed_subset isClosed_closure hbc⟩, ?_, hbc⟩
  intro a ha
  change (b a : ℂ) = 1
  rw [(h1 a).mp ha, Complex.ofReal_one]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {H : X → A} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)

local notation "D" => ManifoldTestFunction 𝓘(ℝ, E) X
local notation "m" => multiplyByCutoff E V hH
local notation "j" => includeCompactTest E V hH
local notation "T" => cutoffFamily E V H

private theorem mul_eq_of_cutoff_one (b c : B) (hc : ∀ a ∈ tsupport b.val, c.val a = 1)
    (f : D) : m b (m c f) = m b f := by
  apply Subtype.ext
  funext x
  change b.val (H x) * (c.val (H x) * f.val x) = b.val (H x) * f.val x
  by_cases hx : H x ∈ tsupport b.val
  · rw [hc _ hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

variable (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) X))
  (hK : ∀ b : ManifoldTestFunction 𝓘(ℝ, V) A, K ≤ K.comap (multiplyByCutoff E V hH b))
local notation "M" => fun b : B => K.mapQ K (m b) (hK b)
local notation "P" => quotientCutoffs E V H K
local notation "N" => almostCompactKernel E V H K

variable [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A]

/-- A representative of the coordinate at `c` realizes every coordinate whose
height support lies where `c` is one. -/
private theorem realizes_smaller_cutoffs (φ : B → D ⧸ K)
    (hp : ∀ b c : B, (M) c (φ b) = (M) b (φ c))
    (b c : B) (hc : ∀ a ∈ tsupport b.val, c.val a = 1) (r : D) (hr : K.mkQ r = φ c) :
    K.mkQ (m b r) = φ b := by
  have he : K.mkQ (m b r) = (M) c (φ b) := by
    rw [hp, ← hr]
    rfl
  rw [he]
  obtain ⟨f, hf⟩ := K.mkQ_surjective (φ b)
  obtain ⟨d, hd⟩ := exists_height_cutoff_on V (f.property.2.isCompact.image hH.continuous)
  have hdf : (M) d (φ b) = φ b := by
    rw [← hf]
    change K.mkQ (m d f) = K.mkQ f
    congr 1
    apply Subtype.ext
    funext x
    change d.val (H x) * f.val x = f.val x
    by_cases hx : x ∈ tsupport f.val
    · rw [hd _ (mem_image_of_mem H hx), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hbd : (M) b (φ d) = φ b := (hp d b).trans hdf
  rw [← hbd]
  obtain ⟨g, hg⟩ := K.mkQ_surjective (φ d)
  rw [← hg]
  change K.mkQ (m c (m b g)) = K.mkQ (m b g)
  have hcomm : m c (m b g) = m b (m c g) := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (c.val (H x)) (b.val (H x)) (g.val x)
  rw [hcomm, mul_eq_of_cutoff_one V E hH b c hc]

/-- Choose representatives on larger and larger height sets. At each step
subtract a compact kernel element to keep all old values on `C n`. -/
private theorem compatible_representatives (φ : B → D ⧸ K)
    (hp : ∀ b c : B, (M) c (φ b) = (M) b (φ c)) (C : CompactExhaustion A) :
    ∃ F : ℕ → D, (∀ n (b : B), tsupport b.val ⊆ C n → K.mkQ (m b (F n)) = φ b) ∧
      ∀ n x, H x ∈ C n → (F (n+1)).val x = (F n).val x := by
  choose c hc hs using exhaustion_cutoff V C
  choose r hr using fun n => K.mkQ_surjective (φ (c (n+1)))
  have hr' (n) (b : B) (hb : tsupport b.val ⊆ C (n+1)) : K.mkQ (m b (r n)) = φ b :=
    realizes_smaller_cutoffs V E hH K hK φ hp b _ (fun a ha => hc _ a (hb ha)) (r n) (hr n)
  let F : ℕ → D := Nat.rec (r 0) (fun n f => r (n+1) - m (c n) (r (n+1) - f))
  have step (n) : F (n+1) = r (n+1) - m (c n) (r (n+1) - F n) := rfl
  have hF (n) : K.mkQ (F n) = K.mkQ (r n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : K.mkQ (m (c n) (F n)) = K.mkQ (m (c n) (r n)) := congrArg ((M) (c n)) ih
      rw [step, map_sub, map_sub, map_sub, he, hr' n _ (hs n),
        hr' (n+1) _ ((hs n).trans (C.subset_succ _)), sub_self, sub_zero]
  refine ⟨F, fun n b hb => ?_, fun n x hx => ?_⟩
  · have he : K.mkQ (m b (F n)) = K.mkQ (m b (r n)) := congrArg ((M) b) (hF n)
    exact he.trans (hr' n b (hb.trans (C.subset_succ _)))
  · rw [step]
    change (r (n+1)).val x - (c n).val (H x) * ((r (n+1)).val x - (F n).val x) = (F n).val x
    rw [hc n _ hx, one_mul, sub_sub_cancel]

private theorem range_quotientCutoffs :
    Set.range P = {φ | ∀ b c : B, (M) c (φ b) = (M) b (φ c)} := by
  ext φ
  constructor
  · rintro ⟨u, rfl⟩ b c
    obtain ⟨f, rfl⟩ := (N).mkQ_surjective u
    change K.mkQ (m c (T f b)) = K.mkQ (m b (T f c))
    congr 1
    apply Subtype.ext
    funext x
    exact mul_left_comm (c.val (H x)) (b.val (H x)) (f.val x)
  · intro hφ
    have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace V A
    let C := CompactExhaustion.choice A
    obtain ⟨F, hF, hs⟩ := compatible_representatives V E hH K hK φ hφ C
    have stab {i k : ℕ} (hik : i ≤ k) (x : X) (hx : H x ∈ C i) : (F k).val x = (F i).val x := by
      induction k, hik using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (hs k x (C.subset hk hx)).trans ih
    choose n hn using fun x => C.exists_mem (H x)
    let g := fun x => (F (n x)).val x
    have hg (b : B) : ∃ f : D, (fun x => b.val (H x) * g x) = f.val ∧ K.mkQ f = φ b := by
      obtain ⟨i, hi⟩ := C.exists_superset_of_isCompact b.property.2
      refine ⟨m b (F i), ?_, hF i b hi⟩
      funext x
      change b.val (H x) * g x = b.val (H x) * (F i).val x
      by_cases hx : H x ∈ tsupport b.val
      · congr 1
        exact (stab (le_max_left (n x) i) x (hn x)).symm.trans (stab (le_max_right _ i) x (hi hx))
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    have hmem : g ∈ almostCompact E V H := by
      intro b
      obtain ⟨f, hf, -⟩ := hg b
      rw [hf]
      exact f.property
    refine ⟨(N).mkQ ⟨g, hmem⟩, funext fun b => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hg b
    change K.mkQ (T ⟨g, hmem⟩ b) = φ b
    exact (congrArg K.mkQ (Subtype.ext hf)).trans hf'

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A]
    [FiniteDimensional ℝ E] in
private theorem continuous_cutoffClasses :
    letI := testTopology E X
    letI := almostCompactTopology E V H
    Continuous (cutoffClasses E V H K) := by
  let := testTopology E X
  let := almostCompactTopology E V H
  have hT : Continuous T := continuous_induced_dom
  exact continuous_pi fun b => K.continuous_mkQ.comp ((continuous_apply b).comp hT)

omit [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A] in
private theorem continuous_quotient_multiplier (b : B) :
    letI := testTopology E X
    Continuous ((M) b) := by
  let := testTopology E X
  exact K.isQuotientMap_mkQ.continuous_iff.mpr
    (K.continuous_mkQ.comp (continuous_multiplyByCutoff E V hH b))

omit [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A]
    [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
include hK in
/-- Correct a lift by a compact test in `K`, leaving its class unchanged. -/
private theorem correct_representative (s : Finset B) (b : B)
    (hb : ∀ c ∈ s, ∀ a ∈ tsupport c.val, b.val a = 1)
    (g : almostCompact E V H) (w : D) (hw : K.mkQ w = K.mkQ (T g b)) :
    ∃ u : almostCompact E V H, (N).mkQ u = (N).mkQ g ∧ ∀ c ∈ s, T u c = m c w := by
  have hk : w - T g b ∈ K := (Submodule.Quotient.eq K).mp hw
  refine ⟨g + j (w - T g b), ?_, ?_⟩
  · rw [map_add]
    suffices he : (N).mkQ (j (w - T g b)) = 0 by rw [he, add_zero]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    apply LinearMap.mem_ker.mpr
    funext c
    change K.mkQ (m c (w - T g b)) = 0
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hK c hk)
  · intro c hc
    have he : m c (T g b) = T g c := by
      apply Subtype.ext
      funext x
      change c.val (H x) * (b.val (H x) * g.val x) = c.val (H x) * g.val x
      by_cases hx : H x ∈ tsupport c.val
      · rw [hb c hc _ hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    rw [map_add, Pi.add_apply]
    change T g c + m c (w - T g b) = m c w
    rw [map_sub, he, add_sub_cancel]

include hK in
private theorem inducing_quotientCutoffs :
    letI := testTopology E X
    letI := almostCompactTopology E V H
    IsInducing P := by
  let := testTopology E X
  let := almostCompactTopology E V H
  have := testTopology_addGroup E (X := X)
  have hP : Continuous P := (N).isQuotientMap_mkQ.continuous_iff.mpr
    (continuous_cutoffClasses V E K (H := H))
  apply isInducing_iff_nhds.mpr
  intro y
  refine le_antisymm (Filter.map_le_iff_le_comap.mp (hP.tendsto y)) ?_
  obtain ⟨f, rfl⟩ := (N).mkQ_surjective y
  intro U hU
  have hi : IsInducing T := ⟨rfl⟩
  have hu := (N).continuous_mkQ.continuousAt (x := f) |>.preimage_mem_nhds hU
  rw [hi.nhds_eq_comap, nhds_pi, Filter.mem_comap] at hu
  obtain ⟨R, hR, hsub⟩ := hu
  obtain ⟨s, W, hW, hs⟩ := Filter.mem_pi'.mp hR
  have hC : IsCompact (⋃ c ∈ s, tsupport c.val) :=
    s.isCompact_biUnion fun c _ => c.property.2
  obtain ⟨b, hb⟩ := exists_height_cutoff_on V hC
  have hb' (c : B) (hc : c ∈ s) (a) (ha : a ∈ tsupport c.val) : b.val a = 1 :=
    hb a (mem_iUnion₂.mpr ⟨c, hc, ha⟩)
  let Z := ⋂ c ∈ s, (m c) ⁻¹' W c
  have hZ : Z ∈ 𝓝 (T f b) := by
    apply (Filter.biInter_finset_mem s).mpr
    intro c hc
    apply (continuous_multiplyByCutoff E V hH c).continuousAt.preimage_mem_nhds
    have he : m c (T f b) = T f c := by
      apply Subtype.ext
      funext x
      change c.val (H x) * (b.val (H x) * f.val x) = c.val (H x) * f.val x
      by_cases hx : H x ∈ tsupport c.val
      · rw [hb' c hc _ hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    rw [he]
    exact hW c
  apply Filter.mem_comap.mpr
  refine ⟨(fun ψ => ψ b) ⁻¹' (K.mkQ '' Z),
    (continuous_apply b).continuousAt.preimage_mem_nhds (K.isOpenMap_mkQ.image_mem_nhds hZ), ?_⟩
  intro z hz
  obtain ⟨g, rfl⟩ := (N).mkQ_surjective z
  obtain ⟨w, hw, hwg⟩ := hz
  obtain ⟨u, hu, he⟩ := correct_representative V E hH K hK s b hb' g w hwg
  rw [← hu]
  apply hsub
  apply hs
  intro c hc
  rw [he c hc]
  exact mem_iInter₂.mp hw c hc

/-- The closed product presentation of the quotient, with both quotient topologies. -/
theorem cutoffQuotient
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) X))
    (hK : ∀ b, K ≤ K.comap (multiplyByCutoff E V hH b)) :
    CutoffQuotientStatement E X V A H hH K hK := by
  let := testTopology E X
  let := almostCompactTopology E V H
  have := testTopology_addGroup E (X := X)
  intro hclosed
  have hR := range_quotientCutoffs V E hH K hK
  refine ⟨?_, ⟨⟨inducing_quotientCutoffs V E hH K hK, ?_⟩, ?_⟩, hR⟩
  · exact isClosed_singleton.preimage (continuous_cutoffClasses V E K (H := H))
  · apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot _ _ le_rfl le_rfl
  · rw [hR]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun b => isClosed_iInter fun c => ?_
    exact isClosed_eq ((continuous_quotient_multiplier V E hH K hK c).comp (continuous_apply b))
      ((continuous_quotient_multiplier V E hH K hK b).comp (continuous_apply c))

end Langlands.Stabilization.Local.WeightedReal
