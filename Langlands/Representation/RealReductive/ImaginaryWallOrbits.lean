import Langlands.Representation.RealReductive.ImaginaryWallFixed
import Langlands.Representation.RealReductive.CompactCartanRootReflection
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The two unit orbits of a semiregular centralizer -/

set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

open Langlands.Shimura.KottwitzReal Set
namespace Langlands.RealReductive.RealReductiveGroup.ImaginaryWall

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {s : R.zeroGroup} (d : R.ImaginaryWall s)
local notation "T₀" => (d.T : R.lieAlgebra)
local notation "C" => Subgroup.centralizer ({s} : Set R.zeroGroup)
local notation "D" => ↥(R.cartanDescentGroup s)
local notation "E" => ℝ × ℂ

theorem connected : ConnectedSpace (R.cartanDescentGroup s) := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_connectedComponent.image (fun g : C => g.val) continuous_subtype_val.continuousOn

theorem lift_exp {X : R.lieAlgebra} (hx : R.adjoint (s : G) X = X)
    (hz : X ∈ R.lieZeroGroup) (t : ℝ) : ∃ g : D, inc s g = R.exp (t • X) := by
  let f (u : ℝ) : C := ⟨⟨R.exp (u • X), hz u⟩, by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Subtype.ext
    have e := R.exp_adjoint_eq (s : G) (u • X)
    rw [map_smul, hx] at e
    exact (eq_mul_inv_iff_mul_eq.mp e)⟩
  have hf : Continuous f := ((R.continuous_exp.comp
    (continuous_id.smul continuous_const)).subtype_mk _).subtype_mk _
  have h1 : (1 : C) ∈ range f := ⟨0, Subtype.ext (Subtype.ext (by
    change R.exp ((0 : ℝ) • X) = 1
    simp))⟩
  have ht : f t ∈ Subgroup.connectedComponentOfOne C :=
    (isPreconnected_range hf).subset_connectedComponent h1 (mem_range_self t)
  exact ⟨⟨(f t).val, Subgroup.mem_map.mpr ⟨f t, ht, rfl⟩⟩, rfl⟩

open private adjoint_exp_smul_eq_of_hasDerivAt from
  Langlands.Representation.RealReductive.CompactCartanRootReflection

theorem rotate (x : ℝ) (z : ℂ) : ∃ g : D,
    R.adjoint (inc s g) (x • T₀ + ‖z‖ • d.V) = d.j (x,z) := by
  obtain ⟨g,hg⟩ := lift_exp d.fixedT (d.uv ▸ lie_mem_lieZeroGroup d.U d.V) z.arg
  let f (t : ℝ) := Real.cos t • d.V + Real.sin t • d.U
  have hf (t : ℝ) : HasDerivAt f ⁅T₀, f t⁆ t := by
    have h := ((Real.hasDerivAt_cos t).smul_const d.V).add ((Real.hasDerivAt_sin t).smul_const d.U)
    have he : ⁅T₀,f t⁆ = -Real.sin t • d.V + Real.cos t • d.U := by
      simp only [f, lie_add, lie_smul, d.tv, d.tu, neg_smul, smul_neg, add_comm]
    rw [he]
    exact h
  have hV := adjoint_exp_smul_eq_of_hasDerivAt R T₀ hf z.arg
  have hT := adjoint_exp_smul_eq_of_hasDerivAt R T₀ (f := fun _ => T₀)
    (fun t => by simpa using hasDerivAt_const t T₀) z.arg
  have hf0 : f 0 = d.V := by simp [f]
  rw [hf0] at hV
  refine ⟨g, ?_⟩
  rw [hg, map_add, map_smul, map_smul, hT, hV, j_apply]
  simp only [f, smul_add, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, add_assoc]

theorem boost (t : ℝ) : ∃ g : D,
    R.adjoint (inc s g) T₀ = Real.cosh t • T₀ + Real.sinh t • d.V ∧
    R.adjoint (inc s g) d.V = Real.sinh t • T₀ + Real.cosh t • d.V := by
  obtain ⟨g,hg⟩ := lift_exp d.fixedUV.1 (d.tv ▸ lie_mem_lieZeroGroup T₀ d.V) t
  have ut : ⁅d.U,T₀⁆ = d.V := by rw [← lie_skew, d.tu, neg_neg]
  have h {X Y : R.lieAlgebra} (hX : ⁅d.U,X⁆ = Y) (hY : ⁅d.U,Y⁆ = X) :
      R.adjoint (R.exp (t • d.U)) X = Real.cosh t • X + Real.sinh t • Y := by
    let f (r : ℝ) := Real.cosh r • X + Real.sinh r • Y
    have hf (r : ℝ) : HasDerivAt f ⁅d.U, f r⁆ r := by
      have he : ⁅d.U,f r⁆ = Real.sinh r • X + Real.cosh r • Y := by
        simp only [f, lie_add, lie_smul, hX, hY, add_comm]
      rw [he]
      exact ((Real.hasDerivAt_cosh r).smul_const X).add ((Real.hasDerivAt_sinh r).smul_const Y)
    simpa [f] using adjoint_exp_smul_eq_of_hasDerivAt R d.U hf t
  exact ⟨g, hg.symm ▸ h ut d.uv, by rw [hg, h d.uv ut, add_comm]⟩

set_option maxHeartbeats 650000 in
theorem elliptic : range (fun g : D => d.act g (1,0)) = rankOneOrbit 1 (1,0) := by
  rw [rankOneOrbit_elliptic one_ne_zero]
  ext ⟨x,z⟩
  constructor
  · rintro ⟨g,hg⟩
    have he (k : D) : (d.act k (1,0)).1 ^ 2 - Complex.normSq (d.act k (1,0)).2 = 1 := by
      simpa [rankOneQuadraticForm, sub_eq_add_neg] using d.quadratic k (1,0)
    have h := he g
    change d.act g (1,0) = (x,z) at hg
    rw [hg] at h
    change x ^ 2 - Complex.normSq z = 1 at h
    have hpos : 0 < x := by
      let := connected (s := s)
      by_contra! hle
      have hc : Continuous (fun k : D => (d.act k (1,0)).1) :=
        (d.continuous_act.comp (show Continuous (fun k : D => (k, ((1,0) : E))) from
          continuous_id.prodMk continuous_const)).fst
      obtain ⟨k,hk⟩ := intermediate_value_univ g 1 hc (show (0 : ℝ) ∈
          Icc (d.act g (1,0)).1 (d.act 1 (1,0)).1 from
        ⟨by simpa [hg] using hle, by simp⟩)
      have h' := he k
      change (d.act k (1,0)).1 = 0 at hk
      rw [hk] at h'
      nlinarith [Complex.normSq_nonneg (d.act k (1,0)).2]
    simp only [mem_ofPred_eq, rankOneQuadraticForm, neg_one_mul, ← sub_eq_add_neg, one_pow,
      div_one, h, true_and]
    nlinarith [Complex.normSq_nonneg z]
  · intro hm
    change rankOneQuadraticForm (-1) (x,z) = 1 ^ 2 ∧ 1 ≤ x / 1 at hm
    simp only [rankOneQuadraticForm, neg_one_mul, one_pow, div_one] at hm
    have he : Real.cosh (Real.arsinh ‖z‖) = x := by
      rw [Real.cosh_arsinh, Complex.sq_norm, show 1 + Complex.normSq z = x ^ 2 by linarith [hm.1],
        Real.sqrt_sq (by linarith [hm.2])]
    obtain ⟨g,hg,_⟩ := d.boost (Real.arsinh ‖z‖)
    obtain ⟨k,hk⟩ := d.rotate x z
    refine ⟨k*g, d.injective ?_⟩
    rw [j_act, jT, map_mul, map_mul, LinearEquiv.mul_apply, hg, he, Real.sinh_arsinh, hk]

theorem split : range (fun g : D => d.act g (0,1)) = rankOneOrbit 1 (0,1) := by
  have e := rankOneOrbit_split (t := 1) one_pos
  rw [Complex.ofReal_one] at e
  rw [e]
  ext ⟨x,z⟩
  constructor
  · rintro ⟨g,hg⟩
    rw [← hg]
    simpa [rankOneQuadraticForm] using d.quadratic g (0,1)
  · intro hm
    change rankOneQuadraticForm (-1) (x,z) = -(1 ^ 2) at hm
    simp only [rankOneQuadraticForm, neg_one_mul, one_pow] at hm
    have he : Real.cosh (Real.arsinh x) = ‖z‖ := by
      rw [Real.cosh_arsinh, show 1 + x ^ 2 = ‖z‖ ^ 2 by rw [Complex.sq_norm]; linarith,
        Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨g,_,hg⟩ := d.boost (Real.arsinh x)
    obtain ⟨k,hk⟩ := d.rotate x z
    refine ⟨k*g, d.injective ?_⟩
    rw [j_act, jV, map_mul, map_mul, LinearEquiv.mul_apply, hg, he, Real.sinh_arsinh, hk]

end Langlands.RealReductive.RealReductiveGroup.ImaginaryWall
