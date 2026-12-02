import Langlands.Automorphic.DivisionMemberGammaShells
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Coefficients of unitary representations of a local division algebra and averaging

Let `D` be a central division algebra over a nonarchimedean local field `K`, with its module
topology, and `π` a unitary representation of `Dˣ` on a complex inner product space `H`.
`unitCoefficient π y z` is the function `x ↦ ⟪y, π(x) z⟫` on the units of `D`, extended by `0`.

For a vector `z` fixed by the congruence subgroup `unitLattice K D k`, the coefficient
`x ↦ ⟪y, π(x) z⟫` is invariant under right multiplication by that subgroup, and
`y ↦ ⟪v, π(y⁻¹) z⟫` under left multiplication. If `f (x + t) = f x` for `x ≠ 0` and
`t ∈ lattice K D (k + 1 + ordD x)`, and `Φ` is a Schwartz–Bruhat function vanishing on a lattice,
then `shellWeight q Φ f` is a Schwartz–Bruhat function (`shellWeight_mem_schwartzBruhat`), hence
integrable for every measure finite on compact sets (`integrable_of_mem_schwartzBruhat`).

Right multiplication by a unit of order `0` preserves every additive Haar measure of `D`
(`map_mul_right_eq_self`). Averaging `z` over the finitely many cosets of `unitLattice K D k` in
`unitLattice K D ℓ`, `ℓ ≤ k`, gives a vector fixed by `unitLattice K D ℓ` (`exists_average`).
If `π` is unitary and a `π`-invariant subspace containing `z` has no nonzero vector fixed by
`unitLattice K D ℓ`, then for every Schwartz–Bruhat function `Ψ` that vanishes on a lattice and is
invariant under right multiplication by `unitLattice K D ℓ` on the shell `m`, the integral over
that shell of `Ψ(y) ⟪z, π(y⁻¹) z⟫` vanishes (`setIntegral_shell_eq_zero`). -/

noncomputable section

open MeasureTheory Topology ValuativeRel Filter
open scoped TensorProduct

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.CentralDivision Langlands.RankinSelberg

universe u v

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

section Coefficient

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : Representation ℂ Dˣ H)

/-- The coefficient `x ↦ ⟪y, π(x) z⟫` on the units of `D`, extended by `0`. -/
def unitCoefficient (y z : H) (x : D) : ℂ := by
  classical
  exact if h : IsUnit x then inner ℂ y (π h.unit z) else 0

theorem unitCoefficient_units (y z : H) (u : Dˣ) :
    unitCoefficient π y z (u : D) = inner ℂ y (π u z) := by
  classical
  simp only [unitCoefficient, u.isUnit, dite_true]
  congr 3
  ext
  rfl

theorem unitCoefficient_zero (y z : H) : unitCoefficient π y z (0 : D) = 0 := by
  classical
  simp [unitCoefficient]

theorem unitCoefficient_inverse_zero (y z : H) :
    unitCoefficient π y z (Ring.inverse (0 : D)) = 0 := by
  rw [Ring.inverse_zero, unitCoefficient_zero]

theorem unitCoefficient_inverse_units (y z : H) (u : Dˣ) :
    unitCoefficient π y z (Ring.inverse (u : D)) = inner ℂ y (π u⁻¹ z) := by
  rw [Ring.inverse_unit, unitCoefficient_units]

/-- Right multiplication by an element fixing `z`. -/
theorem unitCoefficient_mul_right {y z : H} {u : Dˣ} (hu : π u z = z) (x : D) :
    unitCoefficient π y z (x * u) = unitCoefficient π y z x := by
  by_cases hx : x = 0
  · rw [hx, zero_mul]
  · lift x to Dˣ using isUnit_iff_ne_zero.mpr hx
    rw [← Units.val_mul, unitCoefficient_units, unitCoefficient_units, map_mul,
      Module.End.mul_apply, hu]

/-- Left multiplication by an element fixing `z`, for the contragredient coefficient. -/
theorem unitCoefficient_inverse_mul_left {y z : H} {u : Dˣ} (hu : π u⁻¹ z = z) (x : D) :
    unitCoefficient π y z (Ring.inverse (u * x)) = unitCoefficient π y z (Ring.inverse x) := by
  by_cases hx : x = 0
  · rw [hx, mul_zero]
  · lift x to Dˣ using isUnit_iff_ne_zero.mpr hx
    rw [← Units.val_mul, unitCoefficient_inverse_units, unitCoefficient_inverse_units,
      mul_inv_rev, map_mul, Module.End.mul_apply, hu]

/-- Right multiplication by `u` in the contragredient coefficient of a unitary representation. -/
theorem unitCoefficient_inverse_mul_right
    (hπ : ∀ (g : Dˣ) (v w : H), inner ℂ (π g v) (π g w) = inner ℂ v w) (z : H) (u : Dˣ) (x : D) :
    unitCoefficient π z z (Ring.inverse (x * u)) =
      unitCoefficient π (π u z) z (Ring.inverse x) := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, unitCoefficient_inverse_zero, unitCoefficient_inverse_zero]
  · lift x to Dˣ using isUnit_iff_ne_zero.mpr hx
    rw [← Units.val_mul, unitCoefficient_inverse_units, unitCoefficient_inverse_units,
      mul_inv_rev, map_mul, Module.End.mul_apply, ← hπ u z (π u⁻¹ (π x⁻¹ z)),
      ← Module.End.mul_apply (π u), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end Coefficient

section Integrability

variable [TopologicalSpace D] [IsModuleTopology K D]

/-- If `f (x + t) = f x` for `x ≠ 0` and `t` in the lattice of index `k + 1 + ordD x`, `Φ` is
locally constant, compactly supported and vanishes on a lattice, then the weight
`shellWeight q Φ f` is locally constant with compact support. -/
theorem shellWeight_mem_schwartzBruhat (q : ℕ) {Φ f : D → ℂ}
    (hΦ : Φ ∈ schwartzBruhatSubmodule D) {M : ℤ} (hΦ0 : ∀ x ∈ lattice K D M, Φ x = 0) {k : ℕ}
    (hf : ∀ x : D, x ≠ 0 → ∀ t ∈ lattice K D ((k : ℤ) + 1 + ordD K D x), f (x + t) = f x) :
    shellWeight (K := K) q Φ f ∈ schwartzBruhatSubmodule D := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  refine ⟨?_, hΦ.2.mul_right.mul_right⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ lattice K D M
  · refine ⟨lattice K D M, isOpen_lattice M, hx, fun y hy => ?_⟩
    simp only [shellWeight, hΦ0 y hy, hΦ0 x hx, zero_mul]
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
    obtain ⟨U, hUo, hxU, hU⟩ := (IsLocallyConstant.iff_exists_open _).mp hΦ.1 x
    refine ⟨U ∩ {y | y - x ∈ lattice K D ((k : ℤ) + 1 + ordD K D x)},
      hUo.inter ((isOpen_lattice _).preimage (continuous_id.sub continuous_const)),
      ⟨hxU, by simp⟩, fun y ⟨hyU, hy⟩ => ?_⟩
    have hy' : y = x + (y - x) := by abel
    have hfy : f y = f x := by rw [hy']; exact hf x hx0 _ hy
    have hord : ordD K D y = ordD K D x := by
      rw [hy']
      exact ordD_add_of_mem hx0 (lattice_antitone (by omega) hy)
    simp only [shellWeight, hU y hyU, hfy, hord]

omit [DivisionRing D] in
theorem integrable_of_mem_schwartzBruhat [MeasurableSpace D] [BorelSpace D] (μ : Measure D)
    [IsFiniteMeasureOnCompacts μ] {g : D → ℂ} (hg : g ∈ schwartzBruhatSubmodule D) :
    Integrable g μ :=
  hg.1.continuous.integrable_of_hasCompactSupport hg.2

end Integrability

section RightInvariance

theorem valuation_unit_of_ordD_eq_zero {u : D} (hu0 : u ≠ 0) (hu : ordD K D u = 0) :
    localReducedNormIntValuation K D u = 1 := by
  rw [localReducedNormIntValuation_eq_exp hu0, hu, neg_zero, WithZero.exp_zero]

theorem mul_mem_lattice_iff {u : D} (hu0 : u ≠ 0) (hu : ordD K D u = 0) {j : ℤ} {x : D} :
    x * u ∈ lattice K D j ↔ x ∈ lattice K D j := by
  rw [mem_lattice, mem_lattice, map_mul, valuation_unit_of_ordD_eq_zero hu0 hu, mul_one]

theorem mul_mem_shell_iff {u : D} (hu0 : u ≠ 0) (hu : ordD K D u = 0) {m : ℤ} {x : D} :
    x * u ∈ shell K D m ↔ x ∈ shell K D m := by
  simp only [shell, Set.mem_sdiff, SetLike.mem_coe, mul_mem_lattice_iff hu0 hu]

theorem ordD_of_mem_unitLattice {ℓ : ℕ} {u : Dˣ} (hu : u ∈ unitLattice K D ℓ) :
    ordD K D (u : D) = 0 :=
  ordD_unit_of_mem_unitLattice hu

variable [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D]

variable (K) in
/-- Right multiplication by a unit, as a continuous `K`-linear equivalence of `D`. -/
def mulRightCLE (u : Dˣ) : D ≃L[K] D where
  toLinearEquiv := LinearEquiv.ofLinear (LinearMap.mulRight K (u : D))
    (LinearMap.mulRight K ((u⁻¹ : Dˣ) : D)) (by ext x; simp) (by ext x; simp)
  continuous_toFun := by
    have := IsModuleTopology.toContinuousAdd K D
    exact IsModuleTopology.continuous_of_linearMap _
  continuous_invFun := by
    have := IsModuleTopology.toContinuousAdd K D
    exact IsModuleTopology.continuous_of_linearMap _

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [FiniteDimensional K D]
  [Algebra.IsCentral K D] [MeasurableSpace D] [BorelSpace D] in
@[simp]
theorem mulRightCLE_apply (u : Dˣ) (x : D) : mulRightCLE K u x = x * u := rfl

/-- Right multiplication by a unit of order `0` preserves every additive Haar measure. -/
theorem map_mul_right_eq_self (μ : Measure D) [μ.IsAddHaarMeasure] (u : Dˣ)
    (hu : ordD K D (u : D) = 0) : μ.map (mulRightCLE K u) = μ := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  have : IsFiniteDimensionalOverLocalField K D := ⟨inferInstance, inferInstance⟩
  let e := mulRightCLE K u
  have hmapHaar : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  have hL : (μ.map e) (lattice K D 0 : Set D) = μ (lattice K D 0 : Set D) := by
    rw [Measure.map_apply e.continuous.measurable (isOpen_lattice 0).measurableSet]
    congr 1
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe]
    exact mul_mem_lattice_iff u.ne_zero hu
  have hpos : μ (lattice K D 0 : Set D) ≠ 0 :=
    (isOpen_lattice 0).measure_ne_zero μ ⟨0, zero_mem _⟩
  have hfin : μ (lattice K D 0 : Set D) ≠ ⊤ := isCompact_lattice_zero.measure_lt_top.ne
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hL
  have hc : (Measure.addHaarScalarFactor (μ.map e) μ : ENNReal) = 1 := by
    have := (ENNReal.mul_left_inj hpos hfin).mp (hL.trans (one_mul _).symm)
    exact this
  rw [h]
  have hc' : Measure.addHaarScalarFactor (μ.map e) μ = 1 := by exact_mod_cast hc
  rw [hc', one_smul]

/-- Integrals over a shell are unchanged by right multiplication by a unit of order `0`. -/
theorem setIntegral_shell_mul_right (μ : Measure D) [μ.IsAddHaarMeasure] (u : Dˣ)
    (hu : ordD K D (u : D) = 0) (g : D → ℂ) (m : ℤ) :
    ∫ x in shell K D m, g (x * u) ∂μ = ∫ x in shell K D m, g x ∂μ := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  rw [← integral_indicator (measurableSet_shell (K := K) m),
    ← integral_indicator (measurableSet_shell (K := K) m)]
  have hind : (shell K D m).indicator (fun x => g (x * u)) =
      fun x => (shell K D m).indicator g (mulRightCLE K u x) := by
    funext x
    rw [mulRightCLE_apply]
    by_cases hx : x ∈ shell K D m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((mul_mem_shell_iff u.ne_zero hu).mpr hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h => hx ((mul_mem_shell_iff u.ne_zero hu).mp h))]
  rw [hind]
  conv_rhs => rw [← map_mul_right_eq_self μ u hu]
  have hme : MeasurableEmbedding (mulRightCLE K u) :=
    (mulRightCLE K u).toHomeomorph.measurableEmbedding
  rw [hme.integral_map]

end RightInvariance

section Average

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : Representation ℂ Dˣ H)

theorem mem_lattice_zero_of_mem_unitLattice {ℓ : ℕ} {u : Dˣ} (hu : u ∈ unitLattice K D ℓ) :
    (u : D) ∈ lattice K D 0 := by
  rw [mem_lattice, valuation_unit_of_ordD_eq_zero u.ne_zero (ordD_of_mem_unitLattice hu),
    neg_zero, WithZero.exp_zero]

theorem inv_mem_unitLattice {ℓ : ℕ} {u : Dˣ} (hu : u ∈ unitLattice K D ℓ) :
    u⁻¹ ∈ unitLattice K D ℓ := inv_mem hu

variable [TopologicalSpace D] [IsModuleTopology K D]

/-- The cosets of `unitLattice K D k` in `unitLattice K D ℓ`, `ℓ ≤ k`, are finite in number. -/
theorem finite_quotient_unitLattice {ℓ k : ℕ} (_hℓk : ℓ ≤ k) :
    Finite (unitLattice K D ℓ ⧸ (unitLattice K D k).subgroupOf (unitLattice K D ℓ)) := by
  classical
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  let A := lattice K D ((ℓ : ℤ) + 1)
  let B := (lattice K D ((k : ℤ) + 1)).addSubgroupOf A
  have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_lattice _)
  have hBo : IsOpen (B : Set A) := AddSubgroup.addSubgroupOf_isOpen _ _ (isOpen_lattice _)
  have hfin : Finite (A ⧸ B) := AddSubgroup.quotient_finite_of_isOpen B hBo
  let ψ : unitLattice K D ℓ → A := fun g => ⟨((g : Dˣ) : D) - 1, mem_unitLattice.mp g.2⟩
  have key : ∀ g h : unitLattice K D ℓ,
      (QuotientAddGroup.mk (ψ g) : A ⧸ B) = QuotientAddGroup.mk (ψ h) →
        g⁻¹ * h ∈ (unitLattice K D k).subgroupOf (unitLattice K D ℓ) := by
    intro g h hgh
    have h1 : -ψ g + ψ h ∈ B := QuotientAddGroup.eq.mp hgh
    have h2 : -(((g : Dˣ) : D) - 1) + (((h : Dˣ) : D) - 1) ∈ lattice K D ((k : ℤ) + 1) := h1
    rw [Subgroup.mem_subgroupOf, mem_unitLattice]
    have hinv := mem_lattice_zero_of_mem_unitLattice (inv_mem_unitLattice g.2)
    have h3 := mul_mem_lattice hinv h2
    rw [zero_add] at h3
    have h4 : (((g⁻¹ * h : unitLattice K D ℓ) : Dˣ) : D) - 1 =
        (((g : Dˣ)⁻¹ : Dˣ) : D) * (-(((g : Dˣ) : D) - 1) + (((h : Dˣ) : D) - 1)) := by
      rw [show -(((g : Dˣ) : D) - 1) + (((h : Dˣ) : D) - 1) = ((h : Dˣ) : D) - ((g : Dˣ) : D) by
        abel, mul_sub, Units.inv_mul]
      simp
    rw [h4]
    exact h3
  let φ : (unitLattice K D ℓ ⧸ (unitLattice K D k).subgroupOf (unitLattice K D ℓ)) → A ⧸ B :=
    fun c => QuotientAddGroup.mk (ψ c.out)
  refine Finite.of_injective φ fun a b hab => ?_
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
  exact QuotientGroup.eq.mpr (key _ _ hab)

/-- **Averaging over cosets.** For `z` fixed by `unitLattice K D k` and `ℓ ≤ k`, the sum `w` of the
translates of `z` by representatives of the cosets of `unitLattice K D k` in `unitLattice K D ℓ`
is fixed by `unitLattice K D ℓ`, lies in every `π`-invariant subspace containing `z`, and every
additive `λ` with `λ (π u z) = λ z` for `u ∈ unitLattice K D ℓ` has `λ w = N λ z` for the number
`N > 0` of cosets. -/
theorem exists_average {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : H)
    (hz : ∀ u ∈ unitLattice K D k, π u z = z) :
    ∃ (N : ℕ) (w : H), 0 < N ∧ (∀ v ∈ unitLattice K D ℓ, π v w = w) ∧
      (∀ T : Submodule ℂ H, z ∈ T → (∀ g : Dˣ, ∀ x ∈ T, π g x ∈ T) → w ∈ T) ∧
      ∀ Λ : H →+ ℂ, (∀ u ∈ unitLattice K D ℓ, Λ (π u z) = Λ z) → Λ w = N * Λ z := by
  classical
  let G := unitLattice K D ℓ
  let S := (unitLattice K D k).subgroupOf G
  have := finite_quotient_unitLattice (K := K) (D := D) hℓk
  let : Fintype (G ⧸ S) := Fintype.ofFinite _
  let w : H := ∑ c : G ⧸ S, π ((c.out : G) : Dˣ) z
  have hcoset (g : G) : π (((QuotientGroup.mk g : G ⧸ S).out : G) : Dˣ) z = π (g : Dˣ) z := by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S g
    rw [hs, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    have : ((s : G) : Dˣ) ∈ unitLattice K D k := Subgroup.mem_subgroupOf.mp s.2
    rw [hz _ this]
  refine ⟨Fintype.card (G ⧸ S), w, Fintype.card_pos, fun v hv => ?_, fun T hzT hT => ?_,
    fun Λ hΛ => ?_⟩
  · simp only [w, map_sum]
    let σ : Equiv.Perm (G ⧸ S) := MulAction.toPerm (⟨v, hv⟩ : G)
    rw [← Equiv.sum_comp σ (fun c => π ((c.out : G) : Dˣ) z)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hσ : σ c = QuotientGroup.mk ((⟨v, hv⟩ : G) * c.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [hσ, hcoset, ← Module.End.mul_apply, ← map_mul]
    rfl
  · exact Submodule.sum_mem _ fun c _ => hT _ _ hzT
  · simp only [w, map_sum]
    have hc : ∀ c : G ⧸ S, Λ (π ((c.out : G) : Dˣ) z) = Λ z := fun c => hΛ _ (c.out : G).2
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Average

section Vanishing

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : Representation ℂ Dˣ H)
  [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D]

omit [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D] in
/-- The contragredient coefficient is invariant under translation by the lattice of index
`k + 1 + ordD x` near `x ≠ 0`, when `z` is fixed by `unitLattice K D k`. -/
theorem unitCoefficient_inverse_add {k : ℕ} {y z : H} (hz : ∀ u ∈ unitLattice K D k, π u z = z)
    {x : D} (hx : x ≠ 0) {t : D} (ht : t ∈ lattice K D ((k : ℤ) + 1 + ordD K D x)) :
    unitCoefficient π y z (Ring.inverse (x + t)) = unitCoefficient π y z (Ring.inverse x) := by
  have htx : t * x⁻¹ ∈ lattice K D ((k : ℤ) + 1) := by
    have h := mul_mem_lattice ht (mem_lattice_ordD (K := K) x⁻¹)
    rw [ordD_inv hx] at h
    simpa using h
  have h1 : (1 : D) + t * x⁻¹ ≠ 0 := by
    apply add_ne_zero_of_mem (K := K) one_ne_zero
    rw [ordD_one]
    exact lattice_antitone (by omega) htx
  let u : Dˣ := Units.mk0 _ h1
  have hu : u ∈ unitLattice K D k := by
    rw [mem_unitLattice]
    simpa [u] using htx
  have hxt : x + t = (u : D) * x := by
    simp only [u, Units.val_mk0, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  rw [hxt, unitCoefficient_inverse_mul_left π (hz _ (inv_mem hu))]

omit [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D] in
/-- The coefficient is invariant under translation by the lattice of index `k + 1 + ordD x` near
`x ≠ 0`, when `z` is fixed by `unitLattice K D k`. -/
theorem unitCoefficient_add {k : ℕ} {y z : H} (hz : ∀ u ∈ unitLattice K D k, π u z = z)
    {x : D} (hx : x ≠ 0) {t : D} (ht : t ∈ lattice K D ((k : ℤ) + 1 + ordD K D x)) :
    unitCoefficient π y z (x + t) = unitCoefficient π y z x := by
  have htx : x⁻¹ * t ∈ lattice K D ((k : ℤ) + 1) := by
    have h := mul_mem_lattice (mem_lattice_ordD (K := K) x⁻¹) ht
    rw [ordD_inv hx] at h
    simpa using h
  have h1 : (1 : D) + x⁻¹ * t ≠ 0 := by
    apply add_ne_zero_of_mem (K := K) one_ne_zero
    rw [ordD_one]
    exact lattice_antitone (by omega) htx
  let u : Dˣ := Units.mk0 _ h1
  have hu : u ∈ unitLattice K D k := by
    rw [mem_unitLattice]
    simpa [u] using htx
  have hxt : x + t = x * (u : D) := by
    simp only [u, Units.val_mk0, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [hxt, unitCoefficient_mul_right π (hz _ hu)]

/-- **Vanishing of shell integrals.** Let `z ∈ T` be fixed by `unitLattice K D k`, `T` a
`π`-invariant subspace without nonzero vectors fixed by `unitLattice K D ℓ`, `ℓ ≤ k`, and `Ψ` a
Schwartz–Bruhat function vanishing on a lattice and invariant under right multiplication by
`unitLattice K D ℓ` on the shell `m`. Then `∫_{shell m} Ψ(y) ⟪z, π(y⁻¹) z⟫ dy = 0`. -/
theorem setIntegral_shell_eq_zero
    (hπ : ∀ (g : Dˣ) (v w : H), inner ℂ (π g v) (π g w) = inner ℂ v w)
    (μ : Measure D) [μ.IsAddHaarMeasure] {Ψ : D → ℂ} (hΨ : Ψ ∈ schwartzBruhatSubmodule D)
    {M : ℤ} (hΨ0 : ∀ x ∈ lattice K D M, Ψ x = 0) {m : ℤ} {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hΨu : ∀ y ∈ shell K D m, ∀ u ∈ unitLattice K D ℓ, Ψ (y * u) = Ψ y)
    {z : H} (hz : ∀ u ∈ unitLattice K D k, π u z = z) (T : Submodule ℂ H) (hzT : z ∈ T)
    (hT : ∀ g : Dˣ, ∀ x ∈ T, π g x ∈ T)
    (hno : ∀ x ∈ T, (∀ u ∈ unitLattice K D ℓ, π u x = x) → x = 0) :
    ∫ y in shell K D m, Ψ y * unitCoefficient π z z (Ring.inverse y) ∂μ = 0 := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  have hint (v : H) : Integrable (fun y => Ψ y * unitCoefficient π v z (Ring.inverse y)) μ := by
    have h := shellWeight_mem_schwartzBruhat (K := K) 1 hΨ hΨ0
      (f := fun y => unitCoefficient π v z (Ring.inverse y))
      (fun x hx t ht => unitCoefficient_inverse_add π (y := v) hz hx ht)
    have heq : shellWeight (K := K) 1 Ψ (fun y => unitCoefficient π v z (Ring.inverse y)) =
        fun y => Ψ y * unitCoefficient π v z (Ring.inverse y) := by
      funext y
      simp [shellWeight]
    rw [← heq]
    exact integrable_of_mem_schwartzBruhat μ h
  let Λ : H →+ ℂ :=
    { toFun := fun v => ∫ y in shell K D m, Ψ y * unitCoefficient π v z (Ring.inverse y) ∂μ
      map_zero' := by
        simp [unitCoefficient]
      map_add' := fun v v' => by
        rw [← integral_add (hint v).integrableOn (hint v').integrableOn]
        congr 1
        funext y
        by_cases hy : y = 0
        · subst hy
          simp [unitCoefficient_zero]
        · lift y to Dˣ using isUnit_iff_ne_zero.mpr hy
          simp only [unitCoefficient_inverse_units, inner_add_left, mul_add] }
  have hΛ : ∀ u ∈ unitLattice K D ℓ, Λ (π u z) = Λ z := by
    intro u hu
    have hu0 : ordD K D (u : D) = 0 := ordD_of_mem_unitLattice hu
    change (∫ y in shell K D m, Ψ y * unitCoefficient π (π u z) z (Ring.inverse y) ∂μ) =
      ∫ y in shell K D m, Ψ y * unitCoefficient π z z (Ring.inverse y) ∂μ
    rw [← setIntegral_shell_mul_right μ u hu0
      (fun y => Ψ y * unitCoefficient π z z (Ring.inverse y)) m]
    refine setIntegral_congr_fun (measurableSet_shell (K := K) m) fun y hy => ?_
    rw [hΨu y hy u hu, unitCoefficient_inverse_mul_right π hπ z u y]
  obtain ⟨N, w, hN, hwfix, hwT, hwΛ⟩ := exists_average (K := K) π hℓk z hz
  have hw0 : w = 0 := hno w (hwT T hzT hT) hwfix
  have h := hwΛ Λ hΛ
  rw [hw0, map_zero] at h
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hN'

end Vanishing

end Langlands.Automorphic.DivisionHeckeClass
