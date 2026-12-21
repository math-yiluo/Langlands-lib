import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic

/-! # Uniform control of commuting perturbations in a compact open lattice -/

open Filter Topology

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

variable {F V : Type*} [NontriviallyNormedField F] [LieRing V] [LieAlgebra F V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V]

/-- The first entry into the lattice under multiplication by a contracting
scalar lies in this shell. -/
def shell (M : AddSubgroup V) (a : F) : Set V :=
  {z | z ∈ M ∧ a⁻¹ • z ∉ M}

omit [IsTopologicalAddGroup V] in
private theorem enters {M : AddSubgroup V} (ho : IsOpen (M : Set V))
    {a : F} (ha : a ≠ 0) (ha' : ‖a‖ < 1) {w : V} (hw : w ∉ M) :
    ∃ n : ℕ, a ^ n • w ∈ shell M a := by
  classical
  have ht : Tendsto (fun n : ℕ => a ^ n • w) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha').zero_smul_const w
  have he : ∃ n : ℕ, a ^ n • w ∈ M := (ht.eventually (ho.mem_nhds M.zero_mem)).exists
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  have hn := Nat.find_spec he
  cases h : Nat.find he with
  | zero => simp only [h, pow_zero, one_smul] at hn; contradiction
  | succ n =>
    rw [pow_succ', mul_smul, inv_smul_smul₀ ha]
    exact Nat.find_min he (by rw [h]; exact Nat.lt_succ_self _)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [IsTopologicalAddGroup V] in
private theorem uniform [T2Space V] (M : AddSubgroup V)
    (hc : IsCompact (M : Set V)) (ho : IsOpen (M : Set V))
    (hb : Continuous (fun p : V × V => ⁅p.1, p.2⁆))
    (f : V → Y) (hf : Continuous f) (x : V)
    (hr : ∀ y z, f y = f x → f z = f 0 → ⁅y, z⁆ = 0 → z = 0)
    (a : F) (ha : ‖a‖ < 1) :
    ∀ᶠ p : V × V in 𝓝 (x, 0), ∀ n : ℕ, ∀ y ∈ M, ∀ z ∈ shell M a,
      f y = f p.1 → f z = f (a ^ n • p.2) → ⁅y, z⁆ ≠ 0 := by
  let B := ((M : Set V) ×ˢ shell M a) ∩ {p : V × V | ⁅p.1, p.2⁆ = 0}
  have hs : IsCompact (shell M a) :=
    hc.inter_right (ho.preimage (continuous_const.smul continuous_id' :
      Continuous (fun z : V => a⁻¹ • z))).isClosed_compl
  have hB : IsCompact B := (hc.prod hs).inter_right (isClosed_eq hb continuous_const)
  let R := (fun p : V × V => (f p.1, f p.2)) '' B
  have hR : IsClosed R := (hB.image ((hf.comp continuous_fst).prodMk
    (hf.comp continuous_snd))).isClosed
  have hh : (f x, f 0) ∉ R := by
    rintro ⟨⟨y,z⟩, ⟨⟨_, _, hn⟩, hz⟩, e⟩
    have he := hr y z (congrArg Prod.fst e) (congrArg Prod.snd e) hz
    exact hn (by simp [he])
  let A := insert (0 : F) (Set.range fun n : ℕ => a ^ n)
  have hA : IsCompact A :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).isCompact_insert_range
  have hv : ∀ᶠ p : V × V in 𝓝 (x, 0), ∀ c ∈ A, (f p.1, f (c • p.2)) ∉ R := by
    refine hA.eventually_forall_of_forall_eventually ?_
    intro c _
    have hcont : Continuous (fun q : (V × V) × F => (f q.1.1, f (q.2 • q.1.2))) :=
      (hf.comp continuous_fst.fst).prodMk (hf.comp (continuous_snd.smul continuous_fst.snd))
    exact (hR.isOpen_compl.preimage hcont).mem_nhds (by
      change (f x, f (c • (0 : V))) ∉ R
      rwa [smul_zero])
  filter_upwards [hv] with p hp n y hy z hz h₁ h₂ h₃
  exact hp _ (Set.mem_insert_of_mem _ (Set.mem_range_self n))
    ⟨(y,z), ⟨⟨hy, hz⟩, h₃⟩, Prod.ext h₁ h₂⟩

include F in
/-- If no nonzero element in the invariant fibre of zero commutes with an
element of the fibre of `x`, sufficiently close commuting perturbations of
`x` preserve membership in `M` after every invariant-preserving Lie automorphism. -/
theorem eventually_mem_iff [T2Space V] (M : AddSubgroup V)
    (hc : IsCompact (M : Set V)) (ho : IsOpen (M : Set V))
    (hb : Continuous (fun p : V × V => ⁅p.1, p.2⁆))
    (f : V → Y) (hf : Continuous f) (x : V)
    (hr : ∀ y z, f y = f x → f z = f 0 → ⁅y, z⁆ = 0 → z = 0) :
    ∀ᶠ y in 𝓝 x, ⁅x, y⁆ = 0 → ∀ e : V ≃ₗ⁅F⁆ V, (∀ v, f (e v) = f v) →
      (e x ∈ M ↔ e y ∈ M) := by
  obtain ⟨a, ha, hl⟩ := NormedField.exists_norm_lt_one F
  have hu := uniform M hc ho hb f hf x hr a hl
  have hd : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds hd).eventually hu,
    (tendsto_id.prodMk_nhds hd).eventually hu] with y h₁ h₂ hxy e he
  have aux (v : V) (h : ⁅v, y - x⁆ = 0)
      (hu' : ∀ n : ℕ, ∀ u ∈ M, ∀ z ∈ shell M a, f u = f v →
        f z = f (a ^ n • (y - x)) → ⁅u, z⁆ ≠ 0) (hv : e v ∈ M) : e (y - x) ∈ M := by
    by_contra hn
    obtain ⟨n, hn⟩ := enters ho (norm_pos_iff.mp ha) hl hn
    apply hu' n _ hv _ hn (he v)
    · rw [← map_smul, he]
    · rw [lie_smul, ← e.map_lie, h, map_zero, smul_zero]
  constructor
  · intro h
    have hd' := aux x (by rw [lie_sub, hxy, lie_self, sub_zero]) h₁ h
    rw [map_sub] at hd'
    simpa using M.add_mem hd' h
  · intro h
    have hd' := aux y (by rw [lie_sub, lie_self, ← lie_skew y x, hxy, neg_zero, sub_zero]) h₂ h
    rw [map_sub] at hd'
    simpa using M.sub_mem h hd'

end Langlands.Endoscopy.Weighted.CommutingPerturbation
