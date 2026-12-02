import Langlands.Geometry.Building.KPLieFiltrationLeftContinuity

/-! # Trivial action on graded pieces from a uniform gain in depth

Let `L` be periodic supplied Lie filtration data and `g ∈ G(F)`. Suppose that for some
`0 ≤ s ≤ 1` the map `X ↦ Ad(g) X - X` carries `𝔤_{x,t}` into `𝔤_{x,t+s}` for every `t ≥ 0`.
Then it carries `𝔤_{x,r}` into `𝔤_{x,r+s}` for every real `r`
(`adjoint_sub_mem_lieFiltrationReal`). If every element of a subgroup `N` has such a gain with
`s > 0`, then `N` acts trivially on every graded piece `𝔤_{x,r}/𝔤_{x,r+}` and, by evaluation
`(Ad*(n)X - X)(Y) = X(Ad(n⁻¹)Y - Y)`, on every dual graded piece `𝔤*_{x,r}/𝔤*_{x,r+}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel Pointwise CategoryTheory.MonObj NNReal
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {L : P.LieFiltrationData}

/-- `g` raises the depth of every `𝔤_{x,t}`, `t ≥ 0`, by `s`: `Ad(g) X - X ∈ 𝔤_{x,t+s}` for
`X ∈ 𝔤_{x,t}`. -/
def HasDepthGain (L : P.LieFiltrationData) (x : P.Apartment) (g : rationalPoints G) (s : ℝ≥0) :
    Prop :=
  ∀ (t : ℝ≥0) (X : GenericLie 𝒪[F] G), X ∈ L.lieFiltration x t →
    GenericLie.adjoint 𝒪[F] g X - X ∈ L.lieFiltration x (t + s)

/-- Under periodicity a depth gain `s ≤ 1` on the non-negative indices extends to all real
indices: `Ad(g) X - X ∈ 𝔤_{x,r+s}` for `X ∈ 𝔤_{x,r}`. The shifts `n(r)` and `n(r+s)` differ
by at most one; when they differ, a uniformizer is cancelled using `𝔤_{x,t+1} = 𝔪 𝔤_{x,t}`. -/
theorem adjoint_sub_mem_lieFiltrationReal (hL : L.IsPeriodic) {x : P.Apartment}
    {g : rationalPoints G} {s : ℝ≥0} (hs : s ≤ 1) (hg : L.HasDepthGain x g s) {r : ℝ}
    {X : GenericLie 𝒪[F] G} (hX : X ∈ L.lieFiltrationReal x r) :
    GenericLie.adjoint 𝒪[F] g X - X ∈ L.lieFiltrationReal x (r + s) := by
  rw [mem_lieFiltrationReal] at hX ⊢
  intro b hb
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hk' : indexShift (r + s) ≤ indexShift r :=
    Nat.ceil_mono (by linarith [s.2])
  have hk : indexShift r ≤ indexShift (r + s) + 1 := by
    apply Nat.ceil_le.2
    have := Nat.le_ceil (-(r + s))
    push_cast
    linarith
  have hsmul : ∀ c : 𝒪[F], c • (GenericLie.adjoint 𝒪[F] g X - X) =
      GenericLie.adjoint 𝒪[F] g (c • X) - c • X := fun c => by
    rw [smul_sub, map_smul]
  rcases (show indexShift r = indexShift (r + s) ∨ indexShift r = indexShift (r + s) + 1 by
    omega) with hkk | hkk
  · have hidx : shiftedIndex (r + s) = shiftedIndex r + s := by
      apply NNReal.eq
      rw [NNReal.coe_add]
      change r + s + ((indexShift (r + s) : ℕ) : ℝ) = r + ((indexShift r : ℕ) : ℝ) + s
      rw [hkk]
      ring
    rw [hidx, hsmul]
    exact hg _ _ (hX b (hkk ▸ hb))
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    have hϖm : ϖ ∈ 𝓂[F] := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
      exact Ideal.mem_span_singleton_self ϖ
    have hidx : shiftedIndex r + s = shiftedIndex (r + s) + 1 := by
      apply NNReal.eq
      rw [NNReal.coe_add, NNReal.coe_add]
      change r + ((indexShift r : ℕ) : ℝ) + s = r + s + ((indexShift (r + s) : ℕ) : ℝ) + 1
      rw [hkk]
      push_cast
      ring
    have hmem : (ϖ * b) • X ∈ L.lieFiltration x (shiftedIndex r) := by
      refine hX _ ?_
      rw [hkk, pow_succ, mul_comm ϖ b]
      exact Ideal.mul_mem_mul hb hϖm
    have h2 := hg _ _ hmem
    rw [hidx, hL, ← hsmul, mul_smul] at h2
    exact mem_of_smul_mem_maximalIdeal_smul hϖ h2

/-- If every element of `N` has a positive depth gain at most one, then `N` acts trivially on
every graded piece `𝔤_{x,r}/𝔤_{x,r+}`. -/
theorem actsTriviallyOnGraded_of_hasDepthGain (hL : L.IsPeriodic) {x : P.Apartment}
    {N : Subgroup (rationalPoints G)}
    (hN : ∀ n ∈ N, ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ L.HasDepthGain x n s) (r : ℝ) :
    L.ActsTriviallyOnGraded x r N := by
  intro n hn X hX
  obtain ⟨s, hs0, hs1, hg⟩ := hN n hn
  refine L.lieFiltrationReal_le_lieFiltrationPlusReal x ?_
    (adjoint_sub_mem_lieFiltrationReal hL hs1 hg hX)
  have : (0 : ℝ) < s := by exact_mod_cast hs0
  linarith

/-- If every element of `N` has a positive depth gain at most one, then `N` acts trivially on
every dual graded piece `𝔤*_{x,r}/𝔤*_{x,r+}`: for `X ∈ 𝔤*_{x,r}`, `n ∈ N` with gain `s` for
`n⁻¹`, and `Y ∈ 𝔤_{x,t}` with `t > -(r+s)`, `(Ad*(n)X - X)(Y) = X(Ad(n⁻¹)Y - Y) ∈ 𝔪`, so
`Ad*(n)X - X ∈ 𝔤*_{x,r+s}`. -/
theorem actsTriviallyOnDualGraded_of_hasDepthGain (hL : L.IsPeriodic) {x : P.Apartment}
    {N : Subgroup (rationalPoints G)}
    (hN : ∀ n ∈ N, ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ L.HasDepthGain x n s) (r : ℝ) :
    L.ActsTriviallyOnDualGraded x r N := by
  intro n hn X hX
  obtain ⟨s, hs0, hs1, hg⟩ := hN n⁻¹ (inv_mem hn)
  have hs : (0 : ℝ) < s := by exact_mod_cast hs0
  refine L.mem_dualLieFiltrationPlus.2 ⟨r + s, by linarith, ?_⟩
  rw [mem_dualLieFiltration] at hX ⊢
  intro t ht Y hY
  obtain ⟨m, hm, e⟩ := hX (t + s) (by linarith) _ (adjoint_sub_mem_lieFiltrationReal hL hs1 hg hY)
  refine ⟨m, hm, ?_⟩
  rw [e, LinearMap.sub_apply, coadjoint_apply, map_sub]

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
