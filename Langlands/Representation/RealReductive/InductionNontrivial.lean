import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionSmoothing
import Mathlib.Topology.TietzeExtension

/-!
# Normalized induced representations of nonzero representations are nonzero

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K = R.maximalCompact`, let `P : ParabolicPair R` be a parabolic pair with
`M = P.zeroLeviSubgroup`, `σ` a Hilbert representation of `M` on `E = σ.Space` and
`ν ∈ 𝔞*_ℂ`. This module proves that the space `P.normalizedInductionSpace σ ν` of the normalized
induced representation `P.normalizedInduction σ ν` (Knapp 1986, Ch. VII, §1, (7.2), printed
p. 168) is nonzero when `E` is nonzero (`nontrivial_normalizedInductionSpace_of_nontrivial`,
`nontrivial_normalizedInduction`).

The proof produces a nonzero continuous function `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for
`k ∈ K`, `m ∈ K ∩ M` (`exists_isCompactCovariant_ne_zero`); the class of such a function lies in
the space of the induced representation (`toLp_mem_normalizedInductionSpace`, module
`InductionSmoothing`), and it is nonzero in `L²(K, E)` because a Haar measure charges every
nonempty open set. For `v ≠ 0` in `E`, the function `r(m) = Re ⟪v, σ(m) v⟫` on the closed
subgroup `K ∩ M` of `K` extends to a continuous real function `b` on `K` (Tietze extension
theorem), and `ψ` is the average over `K ∩ M` (`compactAverage`, module `InductionDensity`) of
`φ(k) = b(k) v`:
`ψ(k) = ∫_{K ∩ M} σ(m) φ(k m) dm`. At `k = 1` only the values of `b` on `K ∩ M` enter, and
`Re ⟪v, ψ(1)⟫ = ∫_{K ∩ M} r(m)² dm > 0`, since `r` is continuous with `r(1) = ‖v‖² > 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

attribute [local instance] compactLeviMeasurableSpace compactLeviBorelSpace

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

/-- **A nonzero continuous covariant function on `K`.** For `v ≠ 0` in the space of `σ` there
is a continuous `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for `k ∈ K`, `m ∈ K ∩ M` and
`ψ(1) ≠ 0`: the average over `K ∩ M` of `k ↦ b(k) v`, for a continuous extension `b` to `K` of
`m ↦ Re ⟪v, σ(m) v⟫` on `K ∩ M`. -/
theorem exists_isCompactCovariant_ne_zero {v : σ.Space} (hv : v ≠ 0) :
    ∃ ψ : C(R.maximalCompact, σ.Space), P.IsCompactCovariant σ ψ ∧ ψ 1 ≠ 0 := by
  have _ := R.t2Space
  have hσv : Continuous fun m : P.compactLevi => σ.action (P.compactLeviToZeroLevi m) v :=
    (P.continuous_compactLevi_apply σ).comp (continuous_id.prodMk continuous_const)
  let r : C(P.compactLevi, ℝ) :=
    ⟨fun m => RCLike.re ⟪v, σ.action (P.compactLeviToZeroLevi m) v⟫_ℂ,
      RCLike.continuous_re.comp (continuous_const.inner hσv)⟩
  obtain ⟨b, hb⟩ := ContinuousMap.exists_extension
    P.isClosed_compactLevi.isClosedEmbedding_subtypeVal r
  let φ : C(R.maximalCompact, σ.Space) :=
    ⟨fun k => ((b k : ℝ) : ℂ) • v, (Complex.continuous_ofReal.comp b.continuous).smul
      continuous_const⟩
  refine ⟨P.compactAverageMap σ φ, P.isCompactCovariant_compactAverage σ φ, fun h0 => ?_⟩
  have hbr : ∀ m : P.compactLevi, b (m : R.maximalCompact) = r m := fun m =>
    congrArg (fun f : C(P.compactLevi, ℝ) => f m) hb
  -- the integrand of `ψ(1)`
  set F : P.compactLevi → σ.Space := fun m =>
    σ.action (P.compactLeviToZeroLevi m) (φ (1 * (m : R.maximalCompact))) with hF
  have hFint : Integrable F P.compactLeviHaar := P.integrable_compactAverage_integrand σ φ 1
  have hF' : ∀ m, F m = ((r m : ℝ) : ℂ) • σ.action (P.compactLeviToZeroLevi m) v := fun m => by
    simp only [hF, one_mul, φ, ContinuousMap.coe_mk, hbr, map_smul]
  have hFcont : Continuous F := (P.continuous_compactAverage_integrand σ φ).comp
    (continuous_const.prodMk continuous_id)
  have hinner_int : Integrable (fun m => ⟪v, F m⟫_ℂ) P.compactLeviHaar :=
    (continuous_const.inner hFcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : ∀ m, RCLike.re ⟪v, F m⟫_ℂ = r m ^ 2 := fun m => by
    rw [hF', inner_smul_right]
    change Complex.re (((r m : ℝ) : ℂ) * _) = _
    rw [Complex.re_ofReal_mul, sq]
    rfl
  have hpos : 0 < ∫ m, r m ^ 2 ∂P.compactLeviHaar := by
    refine (r.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun m => sq_nonneg _) (x := 1) ?_
    have h1 : r 1 = ‖v‖ ^ 2 := by
      change RCLike.re ⟪v, σ.action (P.compactLeviToZeroLevi 1) v⟫_ℂ = _
      simp only [map_one, one_apply_eq_self]
      exact inner_self_eq_norm_sq v
    rw [h1]
    exact pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  have hzero : ∫ m, F m ∂P.compactLeviHaar = 0 := h0
  have : ∫ m, r m ^ 2 ∂P.compactLeviHaar = 0 := by
    calc ∫ m, r m ^ 2 ∂P.compactLeviHaar
        = ∫ m, RCLike.re ⟪v, F m⟫_ℂ ∂P.compactLeviHaar := by simp only [hre]
      _ = RCLike.re (∫ m, ⟪v, F m⟫_ℂ ∂P.compactLeviHaar) := integral_re hinner_int
      _ = RCLike.re ⟪v, ∫ m, F m ∂P.compactLeviHaar⟫_ℂ := by rw [integral_inner hFint v]
      _ = 0 := by rw [hzero, inner_zero_right, map_zero]
  exact hpos.ne' this

variable (ν : P.ComplexDual)

/-- **The space of the normalized induced representation of a nonzero representation is
nonzero.** -/
theorem nontrivial_normalizedInductionSpace_of_nontrivial [Nontrivial σ.Space] :
    Nontrivial (P.normalizedInductionSpace σ ν) := by
  have _ := R.t2Space
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.Space)
  obtain ⟨ψ, hψ, h1⟩ := P.exists_isCompactCovariant_ne_zero σ hv
  refine ⟨⟨⟨_, P.toLp_mem_normalizedInductionSpace σ ν hψ⟩, 0, fun h => h1 ?_⟩⟩
  have h' : ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ =
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (0 : C(R.maximalCompact, σ.Space)) := by
    rw [map_zero]
    exact congrArg Subtype.val h
  rw [ContinuousMap.toLp_injective R.maximalCompactHaar h']
  rfl

/-- **The normalized induced representation of a nonzero representation is nonzero**: the space
of `P.normalizedInduction σ ν` is nonzero when the space of `σ` is. -/
theorem nontrivial_normalizedInduction [Nontrivial σ.Space] :
    Nontrivial (P.normalizedInduction σ ν).Space :=
  P.nontrivial_normalizedInductionSpace_of_nontrivial σ ν

end ParabolicPair

end Langlands.RealReductive
