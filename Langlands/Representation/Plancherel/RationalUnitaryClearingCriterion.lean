import Langlands.Representation.Plancherel.RationalUnitaryNormPoleClearing

/-! # A density bound criterion for clearing unitary poles -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped NNReal CategoryTheory.MonObj BigOperators

namespace Langlands.Plancherel

open UnramifiedOperatorFamily

universe u uV uW uV' uW'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance clearingCriterionPointTopology : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X

set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => unramifiedRegularFunctions (fun a => (rationalNormCharacters G a).toMul)
set_option hygiene false in
set_option quotPrecheck false in
local notation "X" => unramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Xu" => unitaryUnramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)

variable (hG : GroupScheme.IsConnectedReductive G)

section Criterion

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]

omit [LocallyOfFiniteType G.X.hom] in
/-- A pointwise inequality between continuous real functions on the unitary group extends
from a dense set to the whole group. -/
theorem unitary_le_of_dense {f g : Xu → ℝ} (hf : Continuous f) (hg : Continuous g)
    (D : Set Xu) (hD : Dense D) (h : ∀ z ∈ D, f z ≤ g z) (z : Xu) : f z ≤ g z := by
  have hclosed : IsClosed {z : Xu | f z ≤ g z} := isClosed_le hf hg
  have hsub : D ⊆ {z : Xu | f z ≤ g z} := fun z hz => h z hz
  have hall := hD.closure_eq ▸ closure_minimal hsub hclosed
  exact hall (Set.mem_univ z)

omit [LocallyOfFiniteType G.X.hom] in
include hG in
/-- **The density bounds the square of a clearing product.** Let `U Q N = b N₁` with `N₁`
polynomial and `U` free of unitary zeros, and let `N` satisfy the norm identity
`|n| ‖N v₀‖² = c |d| |b|² σ(v₀)` with `c σ(v₀) > 0` on a dense set of unitary parameters where
`b ≠ 0`. Then `|Q|² |d| ≤ C |n|` at every unitary parameter. -/
theorem exists_sq_bound_of_clearing
    (N : X → V →ₗ[ℂ] W) (b Q U : R) (hU : ∀ z : Xu, U.val (unitaryToUnramified G z) ≠ 0)
    (N₁ : X → V →ₗ[ℂ] W) (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear : ∀ z, U.val z • Q.val z • N z = b.val z • N₁ z)
    (n d : R) (c : ℝ) (hc : 0 < c) (σ : V → ℝ) (v₀ : V) (hv₀ : 0 < σ v₀)
    (D : Set Xu) (hD : Dense D) (hbD : ∀ z ∈ D, b.val (unitaryToUnramified G z) ≠ 0)
    (hid : ∀ z ∈ D, ‖n.val (unitaryToUnramified G z)‖ * ‖N (unitaryToUnramified G z) v₀‖ ^ 2 =
      c * ‖d.val (unitaryToUnramified G z)‖ * ‖b.val (unitaryToUnramified G z)‖ ^ 2 * σ v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Xu, ‖Q.val (unitaryToUnramified G z)‖ ^ 2 *
      ‖d.val (unitaryToUnramified G z)‖ ≤ C * ‖n.val (unitaryToUnramified G z)‖ := by
  have hcoord := rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG
  have : CompactSpace Xu := hcoord.toHomeomorph.symm.compactSpace
  have hu : Continuous (unitaryToUnramified G) :=
    continuous_subtype_val.subtype_mk (fun z => z.property.1)
  have hN₁c : Continuous (fun z : Xu => ‖N₁ (unitaryToUnramified G z) v₀‖) :=
    ((continuous_of_polynomial_univ (fun z => N₁ z v₀) (hN₁ v₀)).comp hu).norm
  obtain ⟨M, hM⟩ := (isCompact_univ.image hN₁c).isBounded.bddAbove
  have hUc : Continuous (fun z : Xu => ‖U.val (unitaryToUnramified G z)‖) :=
    ((continuous_unramifiedRegularFunction _ U).comp hu).norm
  have hne : (Set.univ : Set Xu).Nonempty := ⟨1, Set.mem_univ _⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn hne hUc.continuousOn
  set m := ‖U.val (unitaryToUnramified G z₀)‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hU z₀)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨1, Set.mem_univ _, rfl⟩)
  have hcs : 0 < c * σ v₀ := mul_pos hc hv₀
  refine ⟨M ^ 2 / (c * σ v₀ * m ^ 2), by positivity, ?_⟩
  have hQc : Continuous (fun z : Xu => ‖Q.val (unitaryToUnramified G z)‖ ^ 2 *
      ‖d.val (unitaryToUnramified G z)‖) :=
    (((continuous_unramifiedRegularFunction _ Q).comp hu).norm.pow 2).mul
      ((continuous_unramifiedRegularFunction _ d).comp hu).norm
  have hnc : Continuous (fun z : Xu => M ^ 2 / (c * σ v₀ * m ^ 2) *
      ‖n.val (unitaryToUnramified G z)‖) :=
    continuous_const.mul ((continuous_unramifiedRegularFunction _ n).comp hu).norm
  refine unitary_le_of_dense G hQc hnc D hD ?_
  intro z hz
  set y := unitaryToUnramified G z
  have hbz := hbD z hz
  have h1 : ‖U.val y‖ * ‖Q.val y‖ * ‖N y v₀‖ = ‖b.val y‖ * ‖N₁ y v₀‖ := by
    have := congrArg (fun T : V →ₗ[ℂ] W => ‖T v₀‖) (hclear y)
    simpa only [LinearMap.smul_apply, norm_smul, mul_assoc] using this
  have h2 := hid z hz
  -- `|Q|² |d| c σ(v₀) |U|² = |n| ‖N₁ v₀‖²`
  have hBb : ‖b.val y‖ ≠ 0 := norm_ne_zero_iff.mpr hbz
  have h1sq : ‖U.val y‖ ^ 2 * ‖Q.val y‖ ^ 2 * ‖N y v₀‖ ^ 2 =
      ‖b.val y‖ ^ 2 * ‖N₁ y v₀‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow, h1, mul_pow]
  have e1 : ‖b.val y‖ ^ 2 * (‖Q.val y‖ ^ 2 * c * ‖d.val y‖ * σ v₀ * ‖U.val y‖ ^ 2 -
      ‖n.val y‖ * ‖N₁ y v₀‖ ^ 2) = 0 := by
    linear_combination (-(‖Q.val y‖ ^ 2 * ‖U.val y‖ ^ 2)) * h2 + ‖n.val y‖ * h1sq
  have e1' : ‖Q.val y‖ ^ 2 * ‖d.val y‖ * (c * σ v₀ * ‖U.val y‖ ^ 2) =
      ‖n.val y‖ * ‖N₁ y v₀‖ ^ 2 := by
    have := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero _ hBb)
    linear_combination this
  have hUy : m ≤ ‖U.val y‖ := hz₀ (Set.mem_univ z)
  have hN1y : ‖N₁ y v₀‖ ≤ M := hM ⟨z, Set.mem_univ _, rfl⟩
  have hpos : 0 < c * σ v₀ * ‖U.val y‖ ^ 2 := by
    have := hm.trans_le hUy
    positivity
  have hlhs : ‖Q.val y‖ ^ 2 * ‖d.val y‖ =
      ‖n.val y‖ * ‖N₁ y v₀‖ ^ 2 / (c * σ v₀ * ‖U.val y‖ ^ 2) := by
    rw [← e1', mul_div_assoc, div_self hpos.ne', mul_one]
  change ‖Q.val y‖ ^ 2 * ‖d.val y‖ ≤ M ^ 2 / (c * σ v₀ * m ^ 2) * ‖n.val y‖
  rw [hlhs, div_le_iff₀ hpos]
  have hstep : ‖N₁ y v₀‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN1y 2
  have hstep' : m ^ 2 ≤ ‖U.val y‖ ^ 2 := pow_le_pow_left₀ hm.le hUy 2
  have hm2 : 0 < m ^ 2 := by positivity
  calc ‖n.val y‖ * ‖N₁ y v₀‖ ^ 2 ≤ ‖n.val y‖ * M ^ 2 :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
    _ = M ^ 2 / (c * σ v₀ * m ^ 2) * ‖n.val y‖ * (c * σ v₀ * m ^ 2) := by
        field_simp
    _ ≤ M ^ 2 / (c * σ v₀ * m ^ 2) * ‖n.val y‖ * (c * σ v₀ * ‖U.val y‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hstep' hcs.le

include hG in
/-- **The density bound clears every family with the same density.** Let
`|Q|² |d| ≤ C |n|` at every unitary parameter. Let a polynomial family `N'` with denominator
`b'` satisfy the norm identity `|n| ‖N' w‖² = c' |d| |b'|² σ'(w)` on a dense set of unitary
parameters where `n ≠ 0`. Then `Q` clears every unitary pole of `N' / b'`. -/
theorem exists_unitaryPoleClearing_of_sqBound
    (Q n d : R) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z : Xu, ‖Q.val (unitaryToUnramified G z)‖ ^ 2 *
      ‖d.val (unitaryToUnramified G z)‖ ≤ C * ‖n.val (unitaryToUnramified G z)‖)
    {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    {W' : Type uW'} [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (N' : X → V' →ₗ[ℂ] W') (hN' : IsPolynomialOperatorOn Set.univ (fun z => N' z.val))
    (b' : R) (f' : RationalUnitaryPoleFactorization G b')
    (c' : ℝ) (hc' : 0 ≤ c') (σ' : V' → ℝ) (hσ' : ∀ w, 0 ≤ σ' w)
    (D : Set Xu) (hD : Dense D) (hnD : ∀ z ∈ D, n.val (unitaryToUnramified G z) ≠ 0)
    (hid' : ∀ z ∈ D, ∀ w, ‖n.val (unitaryToUnramified G z)‖ * ‖N' (unitaryToUnramified G z) w‖ ^ 2 =
      c' * ‖d.val (unitaryToUnramified G z)‖ * ‖b'.val (unitaryToUnramified G z)‖ ^ 2 * σ' w) :
    ∃ N₂ : X → V' →ₗ[ℂ] W', IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      ∀ z, f'.remainder.val z • Q.val z • N' z = b'.val z • N₂ z := by
  have hpoly : IsPolynomialOperatorOn Set.univ (fun z => Q.val z.val • N' z.val) := by
    intro w
    exact (hN' w).regular_smul Q
  have hbound' : HasClearedUnitaryBound G (fun z => Q.val z • N' z) b' := by
    apply hasClearedUnitaryBound_of_dense G _ hpoly b' D hD
    intro w
    refine ⟨Real.sqrt (C * c' * σ' w), Real.sqrt_nonneg _, fun z hz => ?_⟩
    set y := unitaryToUnramified G z
    have hn : 0 < ‖n.val y‖ := norm_pos_iff.mpr (hnD z hz)
    have h := hid' z hz w
    have hb := hbound z
    have hsq : (‖Q.val y‖ * ‖N' y w‖) ^ 2 ≤ (Real.sqrt (C * c' * σ' w) * ‖b'.val y‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by have := hσ' w; positivity)]
      have key : ‖n.val y‖ * (‖Q.val y‖ ^ 2 * ‖N' y w‖ ^ 2) ≤
          ‖n.val y‖ * (C * c' * σ' w * ‖b'.val y‖ ^ 2) := by
        calc ‖n.val y‖ * (‖Q.val y‖ ^ 2 * ‖N' y w‖ ^ 2) =
              ‖Q.val y‖ ^ 2 * ‖d.val y‖ * (c' * ‖b'.val y‖ ^ 2 * σ' w) := by
              linear_combination ‖Q.val y‖ ^ 2 * h
          _ ≤ C * ‖n.val y‖ * (c' * ‖b'.val y‖ ^ 2 * σ' w) :=
              mul_le_mul_of_nonneg_right hb (by have := hσ' w; positivity)
          _ = ‖n.val y‖ * (C * c' * σ' w * ‖b'.val y‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left key hn
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    simpa only [LinearMap.smul_apply, norm_smul] using hle
  rw [f'.factorization] at hbound'
  obtain ⟨N₂, hN₂, he, -⟩ := exists_polynomial_operator_quotient_of_unitary_pole_list G hG
    f'.poles (fun z => Q.val z • N' z) hpoly f'.remainder hbound'
  refine ⟨N₂, hN₂, fun z => ?_⟩
  have hb'z : b'.val z =
      (rationalUnitaryPoleProduct G f'.poles).val z * f'.remainder.val z :=
    congrArg (fun t => t.val z) f'.factorization
  rw [he z, smul_smul, hb'z]
  congr 1
  ring

end Criterion

end Langlands.Plancherel
