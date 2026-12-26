import Langlands.Stabilization.Local.WeightedReal.OrbitalCancellation
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Proof of the vanishing of orbital integrals by cancellation over the components -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

section Conj

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation `a ↦ z⁻¹ a z` on a subgroup normalized by `z` and `z⁻¹`, as an
automorphism of topological groups. -/
def subgroupConj (H : Subgroup G) (z : G) (hz : ∀ a ∈ H, z⁻¹ * a * z ∈ H)
    (hz' : ∀ a ∈ H, z * a * z⁻¹ ∈ H) : H ≃ₜ* H where
  toFun a := ⟨z⁻¹ * a * z, hz a a.2⟩
  invFun a := ⟨z * a * z⁻¹, hz' a a.2⟩
  left_inv a := by
    ext
    simp [mul_assoc]
  right_inv a := by
    ext
    simp [mul_assoc]
  map_mul' a b := by
    ext
    simp [mul_assoc]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

@[simp] theorem subgroupConj_apply (H : Subgroup G) (z : G) (hz : ∀ a ∈ H, z⁻¹ * a * z ∈ H)
    (hz' : ∀ a ∈ H, z * a * z⁻¹ ∈ H) (a : H) :
    ((subgroupConj H z hz hz' a : H) : G) = z⁻¹ * a * z := rfl

theorem subgroupConj_iterate (H : Subgroup G) (z : G) (hz : ∀ a ∈ H, z⁻¹ * a * z ∈ H)
    (hz' : ∀ a ∈ H, z * a * z⁻¹ ∈ H) (k : ℕ) (a : H) :
    (((subgroupConj H z hz hz') : H → H)^[k] a : G) = (z ^ k)⁻¹ * a * z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', subgroupConj_apply, ih, pow_succ]
    group

end Conj

section Haar

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- An automorphism of a unimodular group some iterate of which is an inner
automorphism preserves Haar measure. -/
theorem measurePreserving_of_iterate_inner (μ : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (e : H ≃ₜ* H) (k : ℕ) (hk : k ≠ 0) (n : H)
    (he : ∀ a, (e : H → H)^[k] a = n⁻¹ * a * n) : MeasurePreserving e μ μ := by
  have hmeas : Measurable (e : H → H) := e.continuous.measurable
  set c := Measure.haarScalarFactor (μ.map e) μ with hc
  have hmap : μ.map e = c • μ := Measure.isMulLeftInvariant_eq_smul _ _
  have hiter : ∀ j : ℕ, μ.map ((e : H → H)^[j]) = c ^ j • μ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', ← Measure.map_map hmeas (hmeas.iterate j), ih,
        Measure.map_smul, hmap, smul_smul, pow_succ, mul_comm]
      exact hmeas.aemeasurable
  have hinner : μ.map ((e : H → H)^[k]) = μ := by
    have hf : ((e : H → H)^[k]) = (fun a => a * n) ∘ (fun a => n⁻¹ * a) := by
      funext a
      rw [he a]
      rfl
    rw [hf, ← Measure.map_map (measurable_mul_const n) (measurable_const_mul n⁻¹),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have hck : c ^ k = 1 := by
    obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
    have hpos : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK1).ne'
    have hfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
    have h1 := congrArg (fun ν : Measure H => ν K) ((hiter k).symm.trans hinner)
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def] at h1
    have h2 : ((c ^ k : NNReal) : ENNReal) = 1 := by
      have := (ENNReal.mul_eq_right hpos hfin).1 h1
      simpa using this
    exact_mod_cast h2
  have hc1 : c = 1 := by
    have : ((c : ℝ)) ^ k = 1 := by exact_mod_cast hck
    exact_mod_cast (pow_eq_one_iff_of_nonneg c.coe_nonneg hk).1 this
  refine ⟨hmeas, ?_⟩
  rw [hmap, hc1, one_smul]

end Haar

/-- Changing the point along an equality does not change the orbital
integral. -/
theorem orbital_congr_point {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} (B : TwistedSpace G X) {p q : X} (hq : q = p)
    {H : Subgroup G} (h : H ≤ B.centralizer p) (j : H ≤ B.centralizer q) {dg : Measure G}
    (m : OrbitMeasure dg H) (ω : G →* ℂˣ) (f : X → ℂ) :
    orbital B q j m ω f = orbital B p h m ω f := by
  subst hq
  rfl

/-- Vanishing of orbital integrals by cancellation over the components. -/
theorem orbitalCancellation {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} (B : TwistedSpace G X) (p : X)
    {H : Subgroup G} (h : H ≤ B.centralizer p) {dg : Measure G} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg H) (ω : G →* ℂˣ) : OrbitalCancellationStatement B p h m ω := by
  intro hN hF hω f
  classical
  by_cases hH : H ≤ ω.ker
  swap
  · unfold orbital weightedOrbit
    simp [hH]
  obtain ⟨z, hzZ, hzω⟩ := Set.not_subset.1 hω
  have hconj : ∀ y ∈ B.centralizer p, ∀ a ∈ H, y⁻¹ * a * y ∈ H := by
    intro y hy a ha
    have := hN.conj_mem ⟨a, h ha⟩ ha ⟨y, hy⟩⁻¹
    simpa [Subgroup.mem_subgroupOf] using this
  have hconj' : ∀ a ∈ H, z * a * z⁻¹ ∈ H := by
    intro a ha
    simpa using hconj z⁻¹ (inv_mem hzZ) a ha
  let e := subgroupConj H z (hconj z hzZ) hconj'
  have : LocallyCompactSpace H := m.closed.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  set k := (H.subgroupOf (B.centralizer p)).index with hk
  have hk0 : k ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hzk : z ^ k ∈ H := by
    have := Subgroup.pow_index_mem (H.subgroupOf (B.centralizer p)) ⟨z, hzZ⟩
    simpa [Subgroup.mem_subgroupOf] using this
  have hmp : MeasurePreserving e m.dh m.dh := by
    refine measurePreserving_of_iterate_inner m.dh e k hk0 ⟨z ^ k, hzk⟩ (fun a => ?_)
    apply Subtype.ext
    rw [subgroupConj_iterate]
    rfl
  have hcz : B.conj z p = p := hzZ
  have j : H ≤ B.centralizer (B.conj z p) := by
    rw [hcz]
    exact h
  have key := (orbitalCharacter B p z H H h j dg m m e (fun a => rfl) hmp ω f).1
  rw [orbital_congr_point B hcz h j] at key
  have hne : (((ω z)⁻¹ : ℂˣ) : ℂ) ≠ 1 := by
    intro h1
    apply hzω
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    exact inv_eq_one.1 (Units.val_eq_one.1 h1)
  have h0 : ((((ω z)⁻¹ : ℂˣ) : ℂ) - 1) * orbital B p h m ω f = 0 := by
    linear_combination -key
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)

end Langlands.Stabilization.Local.WeightedReal
