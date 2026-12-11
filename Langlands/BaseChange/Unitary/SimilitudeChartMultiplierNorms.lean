import Langlands.BaseChange.Unitary.SimilitudeChartGroup
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90
import Langlands.BaseChange.Unitary.SimilitudeMultiplierNorm

/-! # Multiplier norms on relative similitude charts

For a family of relative similitude groups over one cyclic scalar extension `L / F₀`:

* the relative scalar norms restrict on the common scalars to the norm of `L / F₀`;
* the relative scalar norms map chart multipliers of the extension groups to chart
  multipliers of the ordinary groups;
* the multipliers of the extension groups of norm one are exactly the coboundaries
  `σ(b) / b` of multipliers `b` of the extension groups (Hilbert's Theorem 90). -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

namespace SimilitudeChartDatum

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- On the common scalars, the relative scalar norms are the norm of the common cyclic
algebra over `F₀`. -/
theorem scalarNorm_scalarsₑ (s : D.extension.Lˣ) :
    D.scalarNorm (D.scalarsₑ s) = D.scalars₀ (D.commonNorm s) := by
  funext i
  apply Units.ext
  have : Nontrivial (D.relative i).extension.L := by
    obtain ⟨j⟩ := (D.relative i).extension.nonempty
    exact Pi.nontrivial_at j
  let φ : D.extension.L →+* (D.relative i).extension.L := (D.tensor i).toRingHom.comp
    (Algebra.TensorProduct.includeRight :
      D.extension.L →ₐ[F₀] F i ⊗[F₀] D.extension.L).toRingHom
  have hφ (x : D.extension.L) : φ x = D.tensor i (1 ⊗ₜ[F₀] x) := rfl
  have hpow (k : ℕ) (x : D.extension.L) :
      ((D.relative i).generator ^ k) (φ x) = φ ((D.generator ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hφ, hφ,
        D.tensor_generator]
  apply (algebraMap (F i) (D.relative i).extension.L).injective
  change algebraMap (F i) _ (Algebra.norm (F i) (φ s)) =
    algebraMap (F i) _ (algebraMap F₀ (F i) (Algebra.norm F₀ (s : D.extension.L)))
  rw [← (D.relative i).cyclic.prod_powers_eq_algebraMap_norm, D.degree_eq i]
  simp_rw [hpow]
  rw [← map_prod, D.cyclic.prod_powers_eq_algebraMap_norm, hφ, ← D.tensor_left,
    ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]

theorem mem_Bₑ_iff (b : D.Aₑ) :
    b ∈ D.Bₑ ↔ ∀ i, b i ∈ (D.relative i).upper.multiplier.range := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

theorem mem_B₀_iff (b : D.A₀) :
    b ∈ D.B₀ ↔ ∀ i, b i ∈ (D.relative i).base.multiplier.range := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- The relative scalar norms map chart multipliers of the extension groups to chart
multipliers of the ordinary groups. -/
theorem map_scalarNorm_Qₑ_le (c : ChartMultiplierConstraint) :
    (D.Qₑ c).map D.scalarNorm ≤ D.Q₀ c := by
  rintro _ ⟨b, ⟨hbB, hbC⟩, rfl⟩
  refine ⟨(D.mem_B₀_iff _).2 fun i => (D.relative i).scalarNorm_mem_range_multiplier (b i)
    ((D.mem_Bₑ_iff b).1 hbB i), ?_⟩
  cases c with
  | one =>
    change b ∈ (⊥ : Subgroup D.Aₑ) at hbC
    change D.scalarNorm b ∈ (⊥ : Subgroup D.A₀)
    rw [Subgroup.mem_bot.1 hbC, map_one]
    exact Subgroup.one_mem _
  | common =>
    obtain ⟨s, rfl⟩ := hbC
    exact ⟨D.commonNorm s, (D.scalarNorm_scalarsₑ s).symm⟩

/-- Coboundaries have scalar norm one. -/
theorem scalarNorm_coboundary (b : D.Aₑ) : D.scalarNorm (D.coboundary b) = 1 := by
  funext i
  have h : (D.relative i).scalarNorm (D.scalarAction b i) = (D.relative i).scalarNorm (b i) :=
    Units.ext (Algebra.norm_eq_of_algEquiv (D.relative i).generator ((b i : _)))
  change (D.relative i).scalarNorm (D.scalarAction b i / b i) = 1
  rw [map_div, h, div_self']

/-- Hilbert's Theorem 90 for chart multipliers: the multipliers of the extension groups of
scalar norm one are the coboundaries `σ(b) / b` of multipliers of the extension groups. -/
theorem Bₑ_inf_ker_scalarNorm [NeZero n] :
    D.Bₑ ⊓ D.scalarNorm.ker = D.Bₑ.map D.coboundary := by
  apply le_antisymm
  · rintro b ⟨hbB, hbN⟩
    have h : ∀ i, ∃ a ∈ (D.relative i).upper.multiplier.range,
        Units.map (D.relative i).generator.toRingEquiv.toMonoidHom a / a = b i := fun i =>
      (D.relative i).exists_range_multiplier_coboundary_eq (b i) ((D.mem_Bₑ_iff b).1 hbB i)
        (congrFun (MonoidHom.mem_ker.1 hbN) i)
    choose a ha hab using h
    refine ⟨a, (D.mem_Bₑ_iff a).2 ha, funext fun i => ?_⟩
    rw [← hab i]
    rfl
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨D.action x / x, ?_⟩, D.scalarNorm_coboundary _⟩
    rw [map_div, D.νₑ_action]
    rfl

end SimilitudeChartDatum

end Langlands.BaseChange.Unitary
