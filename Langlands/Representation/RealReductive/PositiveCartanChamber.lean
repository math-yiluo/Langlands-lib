import Langlands.Representation.RealReductive.CartanOrbitMinimum
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.SphericalFunction
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The closed positive chamber in the Cartan decomposition -/

noncomputable section

open Set NormedSpace
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

open private mem_of_centralizes_maximalAbelian from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra
open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

private theorem secondDeriv_nonpos_at_max {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hmax : ∀ t, f t ≤ f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hcrit : deriv f 0 = 0 :=
    (show IsLocalMax f 0 from Filter.Eventually.of_forall hmax).deriv_eq_zero
  have hright := deriv_pos_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hcrit))
  obtain ⟨t, ht, hinterval⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨r, hr, hmean⟩ :=
    exists_deriv_eq_slope f ht hd.continuous.continuousOn hd.differentiableOn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax t))
    (sub_nonneg.mpr ht.le))) (hmean ▸ hinterval hr)

private theorem hasDerivAt_exp_product {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X Z : A) (t : ℝ) :
    let ψ (s : ℝ) := NormedSpace.exp (s • Z) * X * NormedSpace.exp (s • -Z)
    HasDerivAt ψ (Z * ψ t - ψ t * Z) t := by
  dsimp only
  have h := ((hasDerivAt_exp_smul_const' Z t).mul_const X).fun_mul
    (hasDerivAt_exp_smul_const (-Z) t)
  convert h using 1
  noncomm_ring

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem adjoint_mem_pSpace (k : R.maximalCompact) {X : R.lieAlgebra}
    (hX : X ∈ R.pSpace) : R.adjoint (k : G) X ∈ R.pSpace := by
  rw [R.mem_pSpace] at hX ⊢
  let u := R.toUnits (k : G)
  have hk : R.dagger (u : A) * (u : A) = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  have hu : R.dagger (u : A) = (↑u⁻¹ : A) := by
    calc
      R.dagger (u : A) = R.dagger (u : A) * ((u : A) * (↑u⁻¹ : A)) := by
        rw [u.mul_inv, mul_one]
      _ = (↑u⁻¹ : A) := by rw [← mul_assoc, hk, one_mul]
  have hu' : R.dagger (↑u⁻¹ : A) = (u : A) := by rw [← hu, R.dagger.apply_apply]
  simp only [R.coe_adjoint_apply]
  change R.dagger ((u : A) * (X : A) * (↑u⁻¹ : A)) = _
  rw [R.dagger.apply_mul, R.dagger.apply_mul, hu, hu', hX, mul_assoc]

private theorem adjoint_trace_derivatives (X Z D : R.lieAlgebra) :
    let f (t : ℝ) := involutionTraceForm R.dagger
      (R.adjoint (R.exp (t • Z)) X : R.lieAlgebra) D
    let f' (t : ℝ) := involutionTraceForm R.dagger
      (⁅Z, R.adjoint (R.exp (t • Z)) X⁆ : R.lieAlgebra) D
    (∀ t, HasDerivAt f (f' t) t) ∧
      HasDerivAt f' (involutionTraceForm R.dagger (⁅Z, ⁅Z, X⁆⁆ : R.lieAlgebra) D) 0 := by
  let ψ (t : ℝ) := NormedSpace.exp (t • (Z : A)) * (X : A) *
    NormedSpace.exp (t • (-(Z : A)))
  have hψ (t : ℝ) : ((R.adjoint (R.exp (t • Z)) X : R.lieAlgebra) : A) = ψ t := by
    rw [R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, R.coe_toUnits_exp, R.coe_toUnits_exp]
    simp only [ψ, SetLike.val_smul, smul_neg]
    rfl
  let L : A →L[ℝ] ℝ := ((involutionTraceForm R.dagger).flip (D : A)).toContinuousLinearMap
  have hψ' (t : ℝ) : HasDerivAt ψ ((Z : A) * ψ t - ψ t * Z) t :=
    hasDerivAt_exp_product (X : A) (Z : A) t
  have hψ₀ : ψ 0 = (X : A) := by simp [ψ, NormedSpace.exp_zero]
  constructor
  · intro t
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hψ]
    exact L.hasFDerivAt.comp_hasDerivAt t (hψ' t)
  · have h₀ := hψ' 0
    rw [hψ₀] at h₀
    have h := (h₀.const_mul (Z : A)).sub (h₀.mul_const (Z : A))
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hψ]
    exact L.hasFDerivAt.comp_hasDerivAt 0 h

private theorem trace_max_conditions (X D : R.lieAlgebra) (hX : X ∈ R.pSpace)
    (hD : D ∈ R.pSpace)
    (hmax : ∀ k : R.maximalCompact,
      involutionTraceForm R.dagger (R.adjoint (k : G) X : R.lieAlgebra) D ≤
        involutionTraceForm R.dagger (X : A) D) :
    ⁅X, D⁆ = 0 ∧ ∀ (Y : R.lieAlgebra) (a b : ℝ), Y ≠ 0 →
      ⁅X, Y⁆ = a • Y → ⁅D, Y⁆ = b • Y → 0 < b → 0 ≤ a := by
  let B := involutionTraceForm R.dagger
  have hdagX : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp hX)
  have hskewTrace (Z : R.lieAlgebra) (hZ : Z ∈ R.realKAlgebra) :
      B (⁅Z, X⁆ : R.lieAlgebra) D = 0 ∧ B (⁅Z, ⁅Z, X⁆⁆ : R.lieAlgebra) D ≤ 0 := by
    let f (t : ℝ) := B (R.adjoint (R.exp (t • Z)) X : R.lieAlgebra) D
    obtain ⟨hder, hsecond⟩ := R.adjoint_trace_derivatives X Z D
    have hbound (t : ℝ) : f t ≤ f 0 := by
      have h := hmax ⟨R.exp (t • Z), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZ)⟩
      simpa only [f, B, zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] using h
    have hzero := (show IsLocalMax f 0 from Filter.Eventually.of_forall hbound).hasDerivAt_eq_zero
      (hder 0)
    refine ⟨?_, ?_⟩
    · simpa only [B, zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] using hzero
    · have hfun : deriv f = _ := funext fun t => (hder t).deriv
      have hle := secondDeriv_nonpos_at_max (fun t => (hder t).differentiableAt) hbound
      rwa [hfun, hsecond.deriv] at hle
  constructor
  · let Z : R.lieAlgebra := ⁅X, D⁆
    have hZ : Z ∈ R.realKAlgebra := by
      rw [R.mem_realKAlgebra]
      change R.dagger ((X : A) * D - (D : A) * X) = -((X : A) * D - (D : A) * X)
      rw [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_mul, R.mem_pSpace.mp hX,
        R.mem_pSpace.mp hD, neg_sub]
    have he := (hskewTrace Z hZ).1
    rw [← lie_skew Z X, NegMemClass.coe_neg, map_neg, LinearMap.neg_apply,
      involutionTraceForm_bracket_adjoint, hdagX] at he
    by_contra hn
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive
      (show (Z : A) ≠ 0 from fun hz => hn (Subtype.ext hz))
    change -B (Z : A) Z = 0 at he
    linarith
  · intro Y a b hY hXY hDY hb
    let Z := Y - R.daggerLie Y
    let U := Y + R.daggerLie Y
    have hZ : Z ∈ R.realKAlgebra := by
      rw [R.mem_realKAlgebra]
      change R.dagger ((Y : A) - R.dagger (Y : A)) = -((Y : A) - R.dagger (Y : A))
      rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]
    have hdag_bracket (V : R.lieAlgebra) (hV : V ∈ R.pSpace) (c : ℝ)
        (h : ⁅V, Y⁆ = c • Y) : ⁅V, R.daggerLie Y⁆ = (-c) • R.daggerLie Y := by
      have he := congrArg (fun T : R.lieAlgebra => R.dagger (T : A)) h
      change R.dagger ((V : A) * Y - (Y : A) * V) = R.dagger (c • (Y : A)) at he
      rw [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_mul,
        R.mem_pSpace.mp hV, R.dagger.apply_smul] at he
      apply Subtype.ext
      change (V : A) * R.dagger Y - R.dagger Y * (V : A) = (-c) • R.dagger (Y : A)
      rw [neg_smul, ← he, neg_sub]
    have hbracket (V : R.lieAlgebra) (hV : V ∈ R.pSpace) (c : ℝ)
        (h : ⁅V, Y⁆ = c • Y) : ⁅Z, V⁆ = (-c) • U := by
      rw [← lie_skew, show ⁅V, Z⁆ = c • U by
        simp only [Z, U, lie_sub, h, hdag_bracket V hV c h, neg_smul, sub_neg_eq_add, smul_add],
        neg_smul]
    have hU : (U : A) ≠ 0 := by
      intro hz
      have hzero : U = 0 := Subtype.ext hz
      have hDY' : ⁅D, U⁆ = b • Z := by
        dsimp only [U, Z]
        rw [lie_add, hDY, hdag_bracket D hD b hDY, smul_sub, neg_smul, sub_eq_add_neg]
      have hZzero : Z = 0 := by
        rw [hzero, lie_zero, eq_comm, smul_eq_zero] at hDY'
        exact hDY'.resolve_left hb.ne'
      exact hY (by
        have hsum : (2 : ℝ) • Y = 0 := by
          calc
            (2 : ℝ) • Y = U + Z := by dsimp [U, Z]; rw [two_smul]; abel
            _ = 0 := by rw [hzero, hZzero, add_zero]
        exact (smul_eq_zero.mp hsum).resolve_left (by norm_num))
    have hle := (hskewTrace Z hZ).2
    have hzdag : R.daggerLie Z = -Z := Subtype.ext (R.mem_realKAlgebra.mp hZ)
    rw [involutionTraceForm_bracket_adjoint, hzdag, neg_lie, NegMemClass.coe_neg,
      map_neg, hbracket X hX a hXY, hbracket D hD b hDY] at hle
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive hU
    by_contra! ha
    have hh : 0 < (-a) * ((-b) * B (U : A) U) * (-1) := by
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (neg_pos.mpr ha) (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hpos))
        (by norm_num)
    linarith

namespace IwasawaCoordinates

variable {R} (d : R.IwasawaCoordinates)

local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

/-- Every element of `⁰G` has a Cartan decomposition whose split exponent satisfies
the closed chamber inequalities. -/
def PositiveCartanChamberStatement {n : ℕ} (α : Fin n → Module.Dual ℝ d.split) : Prop :=
  ∀ g : R.zeroGroup, ∃ (H : d.split), (H : R.lieAlgebra) ∈ R.lieZeroGroup ∧
    (∀ i, 0 ≤ α i H) ∧ ∃ k₁ k₂ : R.maximalCompact,
      (g : G) = (k₁ : G) * R.exp (H : R.lieAlgebra) * (k₂ : G)

set_option maxHeartbeats 600000 in
theorem positiveCartanChamber {n : ℕ} (b : Module.Basis (Fin n) ℝ N₀)
    (α : Fin n → Module.Dual ℝ d.split) (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra)) : d.PositiveCartanChamberStatement α := by
  intro g
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, X⟩, hg⟩ := e.surjective (g : G)
  rw [show e (k, X) = (k : G) * R.exp X from congrFun he (k, X)] at hg
  let D : R.lieAlgebra := d.direction
  have hD : D ∈ R.pSpace := d.isMaximalAbelian.prop.1 d.direction.property
  let F (k : R.maximalCompact) :=
    involutionTraceForm R.dagger (R.adjoint (k : G) X : R.lieAlgebra) D
  have hc : Continuous F := by
    have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hco : Continuous (fun k : R.maximalCompact =>
        ((R.adjoint (k : G) X : R.lieAlgebra) : A)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    exact (((involutionTraceForm R.dagger).flip (D : A)).continuous_of_finiteDimensional).comp hco
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set R.maximalCompact).Nonempty)
    hc.continuousOn
  let T := R.adjoint (k₀ : G) X
  have hT : T ∈ R.pSpace := R.adjoint_mem_pSpace k₀ X.property
  have hmax (j : R.maximalCompact) :
      involutionTraceForm R.dagger (R.adjoint (j : G) T : R.lieAlgebra) D ≤
        involutionTraceForm R.dagger (T : A) D := by
    have hm : F (j * k₀) ≤ F k₀ := hk₀ (show j * k₀ ∈ univ from trivial)
    simpa only [F, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hm
  obtain ⟨hcomm, hroots⟩ := R.trace_max_conditions T D hT hD hmax
  have hcomm' : ⁅D, T⁆ = 0 := by rw [← lie_skew, hcomm, neg_zero]
  have hsplit : T ∈ d.split := mem_of_centralizes_maximalAbelian R d.isMaximalAbelian hT
    ((d.isRegular T).mp hcomm')
  let H : d.split := ⟨T, hsplit⟩
  have hXexp : R.exp (X : R.lieAlgebra) ∈ R.zeroGroup := by
    have hx := R.zeroGroup.mul_mem (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup k.property))
      g.property
    rwa [← hg, inv_mul_cancel_left] at hx
  have hTexp : R.exp T ∈ R.zeroGroup := by
    rw [R.exp_adjoint_eq]
    have hk₀zero := R.maximalCompact_le_zeroGroup k₀.property
    exact R.zeroGroup.mul_mem (R.zeroGroup.mul_mem hk₀zero hXexp) (R.zeroGroup.inv_mem hk₀zero)
  refine ⟨H, (R.mem_lieZeroGroup_iff_exp T).mpr hTexp, ?_, k * k₀⁻¹, k₀, ?_⟩
  · intro i
    exact hroots _ _ _ (fun h => b.ne_zero i (Subtype.ext h))
      (hroot i H) (hroot i d.direction) (hpos i)
  · rw [← hg]
    change (k : G) * R.exp (X : R.lieAlgebra) =
      (k : G) * (k₀ : G)⁻¹ * R.exp T * (k₀ : G)
    simp only [T, R.exp_adjoint_eq, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end IwasawaCoordinates
end Langlands.RealReductive.RealReductiveGroup
