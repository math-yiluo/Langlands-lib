import Langlands.Representation.RealReductive.CartanWallFactorStatement
import Batteries.Tactic.OpenPrivate

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

open private RealReductiveGroup.exists_isSl2Triple_of_mem_cartanRootSpace
  RealReductiveGroup.lie_cartanCombination_of_mem_cartanRootSpace from
  Langlands.Representation.RealReductive.CartanRootMultiplicity

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h) (i : Fin (finrank ℂ R.complexLieAlgebra))

private theorem triple_exists (hh : R.IsThetaStableCartan h) (hi : B.root i ≠ 0) :
    Nonempty (B.RootTriple i) := by
  obtain ⟨c, U, V, hd, _, _, ht⟩ := RealReductiveGroup.exists_isSl2Triple_of_mem_cartanRootSpace R
    hh hi (B.mem i) (B.b.ne_zero i)
  have hf := (R.cartanRootSpace h (-B.root i)).smul_mem c hd
  refine ⟨⟨hi, _, _, ?_, hf, ht, ?_⟩⟩
  · rw [← ht.lie_e_f]
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add (B.mem i) hf
  · intro Y hY
    obtain ⟨u, v, rfl⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hY
    refine ⟨_, RealReductiveGroup.lie_cartanCombination_of_mem_cartanRootSpace R u v (B.mem i), ?_⟩
    rw [RealReductiveGroup.lie_cartanCombination_of_mem_cartanRootSpace R u v hf, LinearMap.neg_apply,
      LinearMap.neg_apply, mul_neg, ← neg_add, neg_smul]

private theorem cartan_comm (hh : R.IsThetaStableCartan h) {Y Z : R.complexLieAlgebra}
    (hy : Y ∈ R.cartanRootSpace h 0) (hz : Z ∈ R.cartanRootSpace h 0) : ⁅Y, Z⁆ = 0 := by
  obtain ⟨u, v, rfl⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hy
  rw [RealReductiveGroup.lie_cartanCombination_of_mem_cartanRootSpace R u v hz]
  simp

private theorem commute_mod_positive {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type*} [Fintype ι] {b : Basis ι ℂ L} {w : ι → ℝ} (hg : IsGradedBracket b w)
    {X Y x y : L} (h : ⁅X, Y⁆ = 0) (hx : x ∈ Wt b w 0) (hy : y ∈ Wt b w 0)
    (hx' : X - x ∈ Fgt b w 0) (hy' : Y - y ∈ Fgt b w 0) : ⁅x, y⁆ = 0 := by
  have hy'' : Y ∈ Fge b w 0 := by
    have ht : Y - y ∈ Fge b w 0 := supp_mono b (fun _ hi => le_of_lt hi) hy'
    simpa using add_mem ht (wt_le_fge hy)
  have hm := add_mem (hg.lie_mem_fgt_left hx' hy'') (hg.lie_mem_fgt_right (wt_le_fge hx) hy')
  rw [sub_lie, lie_sub, h, zero_sub, sub_eq_add_neg, neg_add_cancel_left] at hm
  have he := projEq_eq_zero b w (neg_mem hm)
  rw [neg_neg, projEq_eq_self b w (hg.lie_mem_wt hx hy)] at he
  exact he

private theorem wall_factor (hh : R.IsThetaStableCartan h) (q : B.RootTriple i)
    (f d : Dual ℝ (h →ₗ[ℝ] ℂ)) (hd : d (B.root i) = 0)
    (hs : ∀ j, 0 < f (B.root j) → j = i ∨ 0 < d (B.root j))
    (T : Module.End ℂ R.complexLieAlgebra) (hl : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆)
    (ht : B.FixesModuloPositive f T) (Y : R.complexLieAlgebra) (hy : Y ∈ R.cartanRootSpace h 0)
    (a : ℂ) (ha : ⁅Y, B.b i⁆ = a • B.b i) :
    T Y - (Y - (q.parameter T * a) • B.b i) ∈ Fgt B.b (d ∘ B.root) 0 := by
  classical
  let c := fun z => B.b.repr (T z - z) i
  let t := fun z => z + c z • B.b i
  have hw (z) (hz : z ∈ R.cartanRootSpace h 0) : t z ∈ Wt B.b (d ∘ B.root) 0 := by
    rw [B.space] at hz
    exact add_mem (supp_mono B.b (fun j hj => by simp only [Function.comp_apply, hj, map_zero]) hz)
      (Submodule.smul_mem _ _ (basis_mem_supp B.b hd))
  have hr (z) (hz : z ∈ R.cartanRootSpace h 0) : T z - t z ∈ Fgt B.b (d ∘ B.root) 0 := by
    intro j hj
    dsimp only [t]
    rw [← sub_sub, map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, B.b.repr_self,
      Finsupp.single_apply]
    split_ifs with he
    · subst j
      simp [c]
    · rw [smul_zero, sub_zero]
      exact ht z hz j (fun hp => hj ((hs j hp).resolve_left (Ne.symm he)))
  have he := commute_mod_positive (B.graded d)
    (show ⁅T q.H, T Y⁆ = 0 by rw [← hl, cartan_comm hh q.memH hy, map_zero])
    (hw _ q.memH) (hw _ hy) (hr _ q.memH) (hr _ hy)
  have hskew : ⁅B.b i, Y⁆ = -(a • B.b i) := by rw [← lie_skew, ha]
  dsimp only [t] at he
  rw [add_lie, lie_add, lie_add, cartan_comm hh q.memH hy, zero_add, lie_smul,
    q.triple.lie_h_e_smul ℂ, smul_lie (R := ℂ) (c q.H) (B.b i) Y, hskew,
    smul_lie (R := ℂ) (c q.H) (B.b i) (c Y • B.b i), lie_smul, lie_self, smul_zero,
    smul_zero, add_zero, smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul] at he
  have he' := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right (B.b.ne_zero i))
  have hc : -(q.parameter T * a) = c Y := by
    change -(-c q.H / 2 * a) = c Y
    linear_combination -he' / 2
  rw [sub_eq_add_neg Y, ← neg_smul, hc]
  exact hr Y hy

end RealReductiveGroup.CartanRootFrame

/-- The parameter read at the coroot works on the entire complex Cartan. -/
theorem cartanWallFactor {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanWallFactorStatement R := by
  intro h hh B i
  exact ⟨B.triple_exists i hh, B.wall_factor i hh⟩

end Langlands.RealReductive
