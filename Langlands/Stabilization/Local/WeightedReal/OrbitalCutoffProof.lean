import Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Extending an orbital pairing by a cutoff around the projected support -/

noncomputable section

open Langlands.Analysis Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

section Locality

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

private theorem cutoff_inside {s U : Set Y} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, F) Y,
      (∀ z ∈ s, ∀ᶠ a in 𝓝 z, b.val a = 1) ∧ Function.support b.val ⊆ U := by
  let := ChartedSpace.locallyCompactSpace F Y
  obtain ⟨T, hT, hsT, hTU⟩ := exists_compact_between hs hU hsU
  obtain ⟨f, h1, h0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, F) (n := ⊤) hs.isClosed hsT
  have ht : Function.support (fun y => (f y : ℂ)) ⊆ T := by
    intro y hy
    by_contra hn
    exact hy (by simp [h0 y hn])
  refine ⟨⟨_, Complex.ofRealCLM.contDiff.contMDiff.comp f.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hT ht⟩, ?_, ht.trans hTU⟩
  intro z hz
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet hz)] with y hy
  change (f y : ℂ) = 1
  simp [hy]

private theorem finite_cutoff {s : Set Y} (hs : s.Finite) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, F) Y, ∀ z ∈ s, ∀ᶠ a in 𝓝 z, b.val a = 1 := by
  obtain ⟨b, hb, _⟩ := cutoff_inside F hs.isCompact isOpen_univ (subset_univ _)
  exact ⟨b, hb⟩

/-- A linear form annihilates any test vanishing near its distributional support. -/
theorem zero_near_orbitalTestSupport (δ : ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ)
    (f : ManifoldTestFunction 𝓘(ℝ, F) Y)
    (hf : ∀ y ∈ orbitalTestSupport δ, ∀ᶠ z in 𝓝 y, f.val z = 0) : δ f = 0 := by
  classical
  let B := multiplyByCutoff F F (contMDiff_id (I := 𝓘(ℝ, F)) (M := Y))
  have hb (y : tsupport f.val) :
      ∃ b : ManifoldTestFunction 𝓘(ℝ, F) Y,
        (∀ᶠ z in 𝓝 y.val, b.val z = 1) ∧ ∀ g, δ (B b g) = 0 := by
    have hn : y.val ∉ orbitalTestSupport δ :=
      fun hy => (notMem_tsupport_iff_eventuallyEq.mpr (hf _ hy)) y.property
    simp only [orbitalTestSupport, mem_ofPred_eq, not_forall, not_exists, not_and, not_not] at hn
    obtain ⟨U, hU, hδ⟩ := hn
    obtain ⟨W, hWU, hW, hyW⟩ := mem_nhds_iff.mp hU
    obtain ⟨b, h1, hsub⟩ := cutoff_inside F (isCompact_singleton (x := y.val))
      hW (singleton_subset_iff.mpr hyW)
    refine ⟨b, h1 _ (mem_singleton _), fun g => hδ _ ?_⟩
    intro x hx
    apply hWU
    apply hsub
    change b.val x * g.val x ≠ 0 at hx
    exact left_ne_zero_of_mul hx
  choose b hb1 hδ using hb
  have hc : IsCompact (tsupport f.val) := f.property.2
  obtain ⟨s, hs⟩ := hc.elim_nhds_subcover' (fun y hy => {z | (b ⟨y, hy⟩).val z = 1})
    (fun y hy => hb1 ⟨y, hy⟩)
  have aux (t : Finset (tsupport f.val)) (g : ManifoldTestFunction 𝓘(ℝ, F) Y)
      (hg : Function.support g.val ⊆ ⋃ i ∈ t, {z | (b i).val z = 1}) : δ g = 0 := by
    induction t using Finset.induction_on generalizing g with
    | empty =>
      have hg0 : g = 0 := by
        apply Subtype.ext
        funext x
        change g.val x = 0
        by_contra h
        simpa using hg (show x ∈ Function.support g.val from h)
      rw [hg0, map_zero]
    | @insert i t _ ih =>
      have hh : δ (g - B (b i) g) = 0 := by
        apply ih
        intro z hz
        change g.val z - (b i).val z * g.val z ≠ 0 at hz
        have hg' : g.val z ≠ 0 := fun h => hz (by rw [h, mul_zero, sub_self])
        obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp (hg hg')
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact False.elim (hz (by rw [show (b j).val z = 1 from hjz, one_mul, sub_self]))
        exact mem_iUnion₂.mpr ⟨j, hj, hjz⟩
      rwa [map_sub, hδ, sub_zero] at hh
  exact aux s f ((subset_tsupport _).trans hs)

end Locality

private theorem orbital_induction {T P : Type*} [AddCommGroup P] [Module ℂ P]
    {O : T → P} {p : orbitalSpan O → Prop}
    (gen : ∀ t, p ⟨O t, mem_orbitalSpan O t⟩) (zero : p 0)
    (add : ∀ δ ε, p δ → p ε → p (δ + ε))
    (smul : ∀ (c : ℂ) δ, p δ → p (c • δ)) (δ : orbitalSpan O) : p δ := by
  refine Submodule.span_induction (p := fun x hx => p ⟨x, hx⟩) ?_ zero ?_ ?_ δ.property
  · rintro _ ⟨t, rfl⟩
    exact gen t
  · exact fun x y hx hy => add ⟨x, hx⟩ ⟨y, hy⟩
  · exact fun c x hx => smul c ⟨x, hx⟩

section Span

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A]
  {K : Y → A} {H : X → A} (hK : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K)
  (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
  {T : Type*} {h : T → A} {O : T → ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ}
  {J : orbitalSpan O →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ}

private theorem finite_projected [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A]
    [IsManifold 𝓘(ℝ, V) ∞ A]
    (ho : ∀ t b f, O t (multiplyByCutoff F V hK b f) = b.val (h t) * O t f)
    (δ : orbitalSpan O) : (K '' orbitalTestSupport δ.val).Finite := by
  have hs : ∃ s : Set A, s.Finite ∧ ∀ b : ManifoldTestFunction 𝓘(ℝ, V) A,
      (∀ z ∈ s, b.val z = 0) → ∀ f, δ.val (multiplyByCutoff F V hK b f) = 0 := by
    induction δ using orbital_induction with
    | gen t =>
      refine ⟨{h t}, finite_singleton _, fun b hb f => ?_⟩
      change O t _ = _
      rw [ho, hb _ (mem_singleton _), zero_mul]
    | zero => exact ⟨∅, finite_empty, fun _ _ _ => rfl⟩
    | add δ ε hd he =>
      obtain ⟨s, hs, hs'⟩ := hd
      obtain ⟨t, ht, ht'⟩ := he
      refine ⟨s ∪ t, hs.union ht, fun b hb f => ?_⟩
      change δ.val _ + ε.val _ = 0
      rw [hs' b (fun z hz => hb z (Or.inl hz)), ht' b (fun z hz => hb z (Or.inr hz)), add_zero]
    | smul c δ hd =>
      obtain ⟨s, hs, hs'⟩ := hd
      refine ⟨s, hs, fun b hb f => ?_⟩
      change c • δ.val _ = 0
      rw [hs' b hb, smul_zero]
  obtain ⟨s, hs, hs'⟩ := hs
  apply hs.subset
  rintro _ ⟨y, hy, rfl⟩
  by_contra hn
  obtain ⟨b, hb, hb'⟩ := cutoff_inside V (isCompact_singleton (x := K y))
    hs.isClosed.isOpen_compl (singleton_subset_iff.mpr hn)
  obtain ⟨f, hf, hδ⟩ := hy {z | b.val (K z) = 1}
    ((hK.continuous.tendsto y).eventually (hb _ (mem_singleton _)))
  have heq : multiplyByCutoff F V hK b f = f := by
    apply Subtype.ext
    funext z
    change b.val (K z) * f.val z = f.val z
    by_cases hz : f.val z = 0
    · rw [hz, mul_zero]
    rw [show b.val (K z) = 1 from hf hz, one_mul]
  apply hδ
  rw [← heq]
  exact hs' b (fun z hz => Classical.byContradiction fun hne => hb' hne hz) f

private theorem intertwine
    (ho : ∀ t b f, O t (multiplyByCutoff F V hK b f) = b.val (h t) * O t f)
    (hj : ∀ t b f, J ⟨O t, mem_orbitalSpan O t⟩ (multiplyByCutoff E V hH b f) =
      b.val (h t) * J ⟨O t, mem_orbitalSpan O t⟩ f)
    (b : ManifoldTestFunction 𝓘(ℝ, V) A) (δ : orbitalSpan O) :
    ∃ ε : orbitalSpan O, (∀ g, ε.val g = δ.val (multiplyByCutoff F V hK b g)) ∧
      ∀ f, J ε f = J δ (multiplyByCutoff E V hH b f) := by
  induction δ using orbital_induction with
  | gen t =>
    refine ⟨b.val (h t) • (⟨O t, mem_orbitalSpan O t⟩ : orbitalSpan O), fun g => ?_, fun f => ?_⟩
    · exact (ho t b g).symm
    · rw [map_smul]
      exact (hj t b f).symm
  | zero =>
    refine ⟨0, fun _ => rfl, fun f => ?_⟩
    rw [map_zero]
    rfl
  | add δ ε hd he =>
    obtain ⟨δ', hδ, hδ'⟩ := hd
    obtain ⟨ε', hε, hε'⟩ := he
    refine ⟨δ' + ε', fun g => ?_, fun f => ?_⟩
    · exact congrArg₂ (· + ·) (hδ g) (hε g)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hδ', hε']
  | smul c δ hd =>
    obtain ⟨δ', hδ, hδ'⟩ := hd
    refine ⟨c • δ', fun g => ?_, fun f => ?_⟩
    · exact congrArg (c • ·) (hδ g)
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hδ']

variable [FiniteDimensional ℝ F] [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ, F) ∞ Y]

private theorem fixed_by_cutoff
    (ho : ∀ t b f, O t (multiplyByCutoff F V hK b f) = b.val (h t) * O t f)
    (hj : ∀ t b f, J ⟨O t, mem_orbitalSpan O t⟩ (multiplyByCutoff E V hH b f) =
      b.val (h t) * J ⟨O t, mem_orbitalSpan O t⟩ f)
    (δ : orbitalSpan O) (b : ManifoldTestFunction 𝓘(ℝ, V) A)
    (hb : ∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ a in 𝓝 z, b.val a = 1)
    (f : ManifoldTestFunction 𝓘(ℝ, E) X) : J δ (multiplyByCutoff E V hH b f) = J δ f := by
  obtain ⟨ε, hε, he⟩ := intertwine hK hH ho hj b δ
  have heq : ε = δ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    rw [hε, ← sub_eq_zero, ← map_sub]
    apply zero_near_orbitalTestSupport F
    intro y hy
    filter_upwards [(hK.continuous.tendsto y).eventually (hb _ ⟨y, hy, rfl⟩)] with z hz
    change b.val (K z) * g.val z - g.val z = 0
    rw [hz, one_mul, sub_self]
  rw [← he, heq]

end Span

set_option maxHeartbeats 800000 in
theorem orbitalCutoff
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (K : Y → A) (H : X → A) (hK : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K)
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    {T : Type*} (h : T → A) (O : T → ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ)
    (J : orbitalSpan O →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ) :
    OrbitalCutoffStatement F Y E X V A K H hK hH h O J := by
  classical
  let := testTopology E X
  let := almostCompactTopology E V H
  intro ho hj
  have hc (δ : orbitalSpan O) : Continuous (J δ) := by
    induction δ using orbital_induction with
    | gen t => exact (hj t).1
    | zero =>
      rw [map_zero]
      exact continuous_const
    | add δ ε hd he =>
      rw [map_add]
      exact hd.add he
    | smul c δ hd =>
      rw [map_smul]
      exact hd.const_smul c
  have hf := finite_projected hK ho
  have hfix := fixed_by_cutoff hK hH ho (J := J) (fun t => (hj t).2)
  choose b hb using fun δ => finite_cutoff V (hf δ)
  let C (a : ManifoldTestFunction 𝓘(ℝ, V) A) :=
    (LinearMap.proj a).comp (cutoffFamily E V H)
  let L (δ : orbitalSpan O) := (J δ).comp (C (b δ))
  have hcut (δ : orbitalSpan O) (a : ManifoldTestFunction 𝓘(ℝ, V) A)
      (ha : ∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ u in 𝓝 z, a.val u = 1)
      (f : almostCompact E V H) : L δ f = J δ (cutoffFamily E V H f a) := by
    change J δ (cutoffFamily E V H f (b δ)) = _
    rw [← hfix δ a ha, ← hfix δ (b δ) (hb δ) (cutoffFamily E V H f a)]
    congr 1
    apply Subtype.ext
    funext x
    exact mul_left_comm (a.val (H x)) ((b δ).val (H x)) (f.val x)
  let Φ : orbitalSpan O →ₗ[ℂ] almostCompact E V H →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := by
        intro δ ε
        obtain ⟨a, ha⟩ := finite_cutoff V (((hf δ).union (hf ε)).union (hf (δ + ε)))
        apply LinearMap.ext
        intro f
        rw [LinearMap.add_apply, hcut (δ + ε) a (fun z hz => ha z (Or.inr hz)),
          hcut δ a (fun z hz => ha z (Or.inl (Or.inl hz))),
          hcut ε a (fun z hz => ha z (Or.inl (Or.inr hz))), map_add, LinearMap.add_apply]
      map_smul' := by
        intro c δ
        obtain ⟨a, ha⟩ := finite_cutoff V ((hf δ).union (hf (c • δ)))
        apply LinearMap.ext
        intro f
        rw [LinearMap.smul_apply, hcut (c • δ) a (fun z hz => ha z (Or.inr hz)),
          hcut δ a (fun z hz => ha z (Or.inl hz)), map_smul, LinearMap.smul_apply]
        rfl }
  refine ⟨hf, Φ, fun δ => ⟨?_, ?_, hcut δ⟩, ?_⟩
  · have hC : Continuous (C (b δ)) := (continuous_apply (b δ)).comp
      (show Continuous (cutoffFamily E V H) from continuous_induced_dom)
    exact (hc δ).comp hC
  · apply LinearMap.ext
    intro g
    exact hfix δ (b δ) (hb δ) g
  · intro Ψ hΨ
    apply LinearMap.ext
    intro δ
    apply LinearMap.ext
    intro f
    exact (hΨ δ).2.2 (b δ) (hb δ) f

end Langlands.Stabilization.Local.WeightedReal
