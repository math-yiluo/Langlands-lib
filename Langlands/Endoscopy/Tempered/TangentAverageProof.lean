import Langlands.Endoscopy.Tempered.TangentAverageStatement

/-! # Lattice averaging after contracting the center -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation HarmonicAnalysis.Distribution
  Hecke.TestFunction

namespace TangentAverage

variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {G : Type*} [Group G] [TopologicalSpace G] [MulAction G Y] [ContinuousSMul G Y]
    (L : AddSubgroup Y) (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y))
    (add : ∀ (g : G) (x y : Y), g • (x + y) = g • x + g • y)

omit [TopologicalSpace Y] [IsTopologicalAddGroup Y] in
private theorem same (x y : Y) :
    QuotientAddGroup.mk' L x = QuotientAddGroup.mk' L y ↔ x - y ∈ L := by
  rw [QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using L.neg_mem ht
  · intro h
    exact ⟨y - x, by simpa using L.neg_mem h, by abel⟩

include add in
private theorem moved (k : G) (hk : ∀ y : Y, k • y ∈ L ↔ y ∈ L)
    (x v : Y) (hv : k • x - x - v ∈ L) :
    pullback (Homeomorph.smul k⁻¹) (latticeCosetTest L ho hc x) =
      latticeCosetTest L ho hc (x + v) := by
  classical
  apply Hecke.TestFunction.ext
  intro y
  change latticeCosetTest L ho hc x (k⁻¹ • y) = _
  have he : QuotientAddGroup.mk' L (k • x) = QuotientAddGroup.mk' L (x + v) :=
    (same L _ _).mpr (by rw [← sub_sub]; exact hv)
  have hs : k • (k⁻¹ • y - x) = y - k • x := by
    apply eq_sub_of_add_eq
    rw [← add, sub_add_cancel, smul_inv_smul]
  rw [latticeCosetTest_apply, latticeCosetTest_apply, ← he]
  apply if_congr _ rfl rfl
  rw [same, same, ← hk (k⁻¹ • y - x), hs]

include add in
private theorem average (g : G) (x : Y) (K : Set G) (hg : g⁻¹ ∈ K)
    (hm : ∀ r ∈ L, ∃ k : G, k⁻¹ ∈ K ∧ (∀ y : Y, k • y ∈ L ↔ y ∈ L) ∧
      k • x - x - g⁻¹ • r ∈ L) :
    ∃ f ∈ latticeInvariantTests L,
      (∀ y : Y, f y ≠ 0 → ∃ r ∈ L, ∃ s ∈ L, y = g • x + (r + g • s)) ∧
      ∀ T : Distribution Y,
        (∀ k ∈ K, ∀ φ ∈ latticeInvariantTests L, pushforward (Homeomorph.smul k) T φ = T φ) →
        T f = T (latticeCosetTest L ho hc x) := by
  classical
  let π := QuotientAddGroup.mk' L
  let u : Y →+ (Y ⧸ L) := π.comp (AddMonoidHom.mk' (fun y => g⁻¹ • y) (add g⁻¹))
  let M := L.map u
  have hπ : IsLocallyConstant π := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have hv := (Homeomorph.addLeft y).isOpenMap _ ho
    filter_upwards [hv.mem_nhds (show y ∈ Homeomorph.addLeft y '' (L : Set Y)
      from ⟨0, L.zero_mem, add_zero y⟩)] with z hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact (same L (y + s) y).mpr (by simpa using hs)
  let : TopologicalSpace (Y ⧸ L) := ⊥
  let : DiscreteTopology (Y ⧸ L) := ⟨rfl⟩
  have hu : Continuous u := hπ.continuous.comp (continuous_const_smul g⁻¹)
  let : Fintype M := (hc.image hu).finite_of_discrete.fintype
  have hr (q : M) : ∃ r ∈ L, u r = q.val := q.property
  choose r hrL hrq using hr
  let b (q : M) := pullback (Homeomorph.smul g⁻¹)
    (latticeCosetTest L ho hc (x + g⁻¹ • r q))
  let f := ∑ q : M, b q
  have val (y : Y) : f y = if u y - π x ∈ M then 1 else 0 := by
    have e (q : M) : b q y = if u y - π x = q.val then 1 else 0 := by
      change latticeCosetTest L ho hc (x + g⁻¹ • r q) (g⁻¹ • y) = _
      rw [latticeCosetTest_apply, map_add, ← hrq]
      apply if_congr _ rfl rfl
      exact sub_eq_iff_eq_add'.symm
    simp only [f, Submodule.coe_sum, Finset.sum_apply, e]
    by_cases h : u y - π x ∈ M
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨_, h⟩ : M)]
      · exact ite_eq_left rfl
      · intro q _ hq
        exact ite_eq_right (fun h' => hq (Subtype.ext h'.symm))
      · simp
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun q _ =>
        ite_eq_right fun (h' : u y - π x = q.val) => h (h'.symm ▸ q.property)
  have hf : f ∈ latticeInvariantTests L := by
    intro t ht y
    have ht' : u t ∈ M := ⟨t, ht, rfl⟩
    rw [val, val, map_add, add_sub_right_comm, M.add_mem_cancel_right ht']
  refine ⟨(Fintype.card M : ℂ)⁻¹ • f, (latticeInvariantTests L).smul_mem _ hf, ?_, ?_⟩
  · intro y hy
    have h : u y - π x ∈ M := by
      by_contra hn
      apply hy
      rw [Submodule.coe_smul, Pi.smul_apply, val, ite_eq_right hn, smul_zero]
    obtain ⟨t, ht, he⟩ := h
    have hs : g⁻¹ • y - (x + g⁻¹ • t) ∈ L := by
      apply (same L _ _).mp
      rw [map_add]
      exact sub_eq_iff_eq_add'.mp he.symm
    refine ⟨t, ht, _, hs, ?_⟩
    have h' : g • (x + g⁻¹ • t + (g⁻¹ • y - (x + g⁻¹ • t))) = y := by
      rw [add_sub_cancel, smul_inv_smul]
    rw [add, add, smul_inv_smul, add_assoc] at h'
    exact h'.symm
  · intro T hT
    have he (q : M) : T (b q) = T (latticeCosetTest L ho hc x) := by
      obtain ⟨k, hk, hs, hd⟩ := hm (r q) (hrL q)
      change pushforward (Homeomorph.smul g⁻¹) T (latticeCosetTest L ho hc _) = _
      rw [hT _ hg _ (latticeCosetTest_mem _ _ _ _), ← moved L ho hc add k hs x _ hd]
      exact hT _ hk _ (latticeCosetTest_mem _ _ _ _)
    have hn : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [map_smul, f, map_sum, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      smul_eq_mul, inv_mul_cancel_left₀ hn]

variable [IsTopologicalGroup G] {F : Type} [Field F] [Module F Y] (p : Fˣ)

omit [IsTopologicalAddGroup Y] in
include ho hc in
private theorem stabilizes :
    ∀ᶠ k : G in 𝓝 1, ∀ y : Y, k • y ∈ L ↔ y ∈ L := by
  have h : ∀ᶠ k : G in 𝓝 1, ∀ y ∈ L, k • y ∈ L := by
    let W := {q : G × Y | q.1 • q.2 ∈ L}
    have hw : IsOpen W := ho.preimage continuous_smul
    have hs : ({1} : Set G) ×ˢ (L : Set Y) ⊆ W := by
      rintro ⟨k, y⟩ ⟨hk, hy⟩
      change k = 1 at hk
      change k • y ∈ L
      rwa [hk, one_smul]
    obtain ⟨U, V, hu, -, hU, hV, hv⟩ := generalized_tube_lemma isCompact_singleton hc hw hs
    filter_upwards [hu.mem_nhds (hU (Set.mem_singleton _))] with k hk
    exact fun y hy => hv (a := (k, y)) ⟨hk, hV hy⟩
  have hi : Tendsto (fun k : G => k⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  filter_upwards [h, hi.eventually h] with k hk hk'
  exact fun y => ⟨fun hy => by simpa using hk' (k • y) hy, hk y⟩

include ho hc in
private theorem moves (g : G) (z : Y) (K : Set G) (hK : K ∈ 𝓝 1)
    (ht : ∀ r ∈ L, ∃ u : Y, u - g⁻¹ • r ∈ L ∧ OrbitDirection G p z u) :
    ∀ᶠ q : ℕ × Y in atTop ×ˢ 𝓝 z, ∀ r ∈ L,
      ∃ k : G, k⁻¹ ∈ K ∧ (∀ y : Y, k • y ∈ L ↔ y ∈ L) ∧
        (p ^ (q.1 + 1))⁻¹ • (k • q.2 - q.2) - g⁻¹ • r ∈ L := by
  let P (q : ℕ × Y) (r : Y) := ∃ k : G, k⁻¹ ∈ K ∧ (∀ y : Y, k • y ∈ L ↔ y ∈ L) ∧
    (p ^ (q.1 + 1))⁻¹ • (k • q.2 - q.2) - g⁻¹ • r ∈ L
  apply hc.induction_on (p := fun S => ∀ᶠ q : ℕ × Y in atTop ×ˢ 𝓝 z, ∀ r ∈ S, P q r)
  · exact Eventually.of_forall fun _ _ hr => hr.elim
  · exact fun _ _ hst h => h.mono fun _ hq r hr => hq r (hst hr)
  · intro S T hs ht'
    filter_upwards [hs, ht'] with q hq hq'
    exact fun r hr => hr.elim (hq r) (hq' r)
  · intro r hr
    obtain ⟨u, hu, k, hk, hku⟩ := ht r hr
    let V := {s : Y | g⁻¹ • r - g⁻¹ • s ∈ L}
    have hV : V ∈ 𝓝 r := by
      apply (ho.preimage (continuous_const.sub (continuous_const_smul g⁻¹))).mem_nhds
      change g⁻¹ • r - g⁻¹ • r ∈ L
      simp
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    have hi : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 1) := by simpa using hk.inv
    have hd := (hku.sub_const (g⁻¹ • r)).eventually (ho.mem_nhds hu)
    filter_upwards [tendsto_fst.eventually (hi.eventually hK),
      tendsto_fst.eventually (hk.eventually (stabilizes L ho hc)), hd] with q hKq hst hdq
    intro s hs
    refine ⟨k q.1, hKq, hst, ?_⟩
    have he : (p ^ (q.1 + 1))⁻¹ • (k q.1 • q.2 - q.2) - g⁻¹ • r +
        (g⁻¹ • r - g⁻¹ • s) ∈ L := L.add_mem hdq hs
    rwa [sub_add_sub_cancel] at he

variable [TopologicalSpace F] [ContinuousSMul F Y]

omit [IsTopologicalGroup G] in
include hc in
private theorem support (g : G) (z : Y) (A : Set Y) (hao : IsOpen A)
    (hz : p⁻¹ • g • z ∈ A) (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0)) :
    ∀ᶠ q : ℕ × Y in atTop ×ˢ 𝓝 z, ∀ r ∈ L, ∀ s ∈ L,
      p⁻¹ • g • q.2 + (p : F) ^ q.1 • (r + g • s) ∈ A := by
  let W := {a : (F × Y) × (Y × Y) | p⁻¹ • g • a.1.2 + a.1.1 • (a.2.1 + g • a.2.2) ∈ A}
  have hw : IsOpen W := hao.preimage (f := fun a : (F × Y) × (Y × Y) =>
    p⁻¹ • g • a.1.2 + a.1.1 • (a.2.1 + g • a.2.2)) (by fun_prop)
  have hs : ({(0, z)} : Set (F × Y)) ×ˢ ((L : Set Y) ×ˢ (L : Set Y)) ⊆ W := by
    rintro ⟨q, r, s⟩ ⟨hq, -⟩
    change q = _ at hq
    change p⁻¹ • g • q.2 + q.1 • (r + g • s) ∈ A
    simpa only [hq, zero_smul, add_zero] using hz
  obtain ⟨U, V, hu, -, hU, hV, hv⟩ :=
    generalized_tube_lemma isCompact_singleton (hc.prod hc) hw hs
  have ht : Tendsto (fun q : ℕ × Y => ((p : F) ^ q.1, q.2)) (atTop ×ˢ 𝓝 z) (𝓝 (0, z)) :=
    (hp.comp tendsto_fst).prodMk_nhds tendsto_snd
  filter_upwards [ht.eventually (hu.mem_nhds (hU (Set.mem_singleton _)))] with q hq
  exact fun r hr s hs' => hv (a := (((p : F) ^ q.1, q.2), r, s)) ⟨hq, hV ⟨hr, hs'⟩⟩

end TangentAverage

universe g

open TangentAverage in
/-- First-order orbit directions supply `ShellAverages`, with translation level `L` and
the compact set obtained by adjoining `g⁻¹` to a compact neighborhood of `1`. -/
theorem tangentAverage : TangentAverageStatement.{g} := by
  intro F _ _ Y _ _ _ _ _ G _ _ _ _ _ _ _ p N A L ho hc hp hao add ht z hz hzN
  obtain ⟨g, hg, hg'⟩ := ht z hz hzN
  obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds (1 : G)
  let K := insert g⁻¹ B
  have hK : K ∈ 𝓝 1 := mem_of_superset hB (Set.subset_insert _ _)
  have hm := moves L ho hc p g z K hK hg'
  have hs := support L hc p g z A hao hg hp
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp (hm.and hs)
  refine ⟨V, hV, K, hBc.insert _, L, ho, hc, ?_⟩
  filter_upwards [hD] with n hn
  intro x hx
  obtain ⟨hd, ha⟩ := h (a := (n, p ^ (n + 1) • x)) ⟨hn, hx⟩
  have comm (k : G) (a : Fˣ) : k • a • x = a • k • x := smul_comm k (a : F) x
  obtain ⟨f, hf, hu, he⟩ := average L ho hc add g x K (Set.mem_insert _ _) (by
    intro r hr
    obtain ⟨k, hk, hst, hkr⟩ := hd r hr
    refine ⟨k, hk, hst, ?_⟩
    simpa only [comm, ← smul_sub, inv_smul_smul] using hkr)
  refine ⟨f, hf, ?_, he⟩
  intro y hy
  obtain ⟨r, hr, s, hs', rfl⟩ := hu y hy
  have hx' : p⁻¹ • g • p ^ (n + 1) • x = p ^ n • g • x := by
    rw [comm, pow_succ', mul_smul, inv_smul_smul]
  rw [smul_add, ← hx', Units.smul_def (p ^ n), Units.val_pow_eq_pow_val]
  exact ha r hr s hs'

end Langlands.Endoscopy.Tempered
