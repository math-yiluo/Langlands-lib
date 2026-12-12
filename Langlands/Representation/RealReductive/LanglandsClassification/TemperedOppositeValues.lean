import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeKeyLemma

/-!
# The compact values of the opposite intertwiner

For a Harish-Chandra vector `x` of normalized induction from open-chamber Langlands data, the
function `oppositeValue x : K → σ.Space` is the function `f_x` with `f_x(k)` the
`K ∩ M`-finite vector representing the scalar integrals `w ↦ ∫ ⟪w, F_x(k n̄)⟫ dn̄` against
`K ∩ M`-finite vectors `w`. It is determined by this property, depends linearly on `x`, is
`K`-equivariant, and is `K ∩ M`-covariant. A smooth vector `F'` of the induction from the
opposite parabolic pair whose restriction to `K` is `f_x` satisfies the scalar opposite
intertwining formula `⟪z, F'(g)⟫ = ∫ ⟪z, F_x(g n̄)⟫ dn̄` at every `g ∈ G` and every
`K ∩ M`-finite `z`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))

open Classical in
/-- A `K ∩ M`-finite vector representing `w ↦ ∫ ⟪w, F_a(n̄)⟫ dn̄` on the `K ∩ M`-finite
vectors, when one exists, and `0` otherwise. -/
def representingVector (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    σ.Space :=
  if h : ∃ y ∈ leviHC P σ, ∀ w ∈ leviHC P σ,
      ⟪w, y⟫_ℂ = scalarIntegral represent μ a 1 w then h.choose else 0

/-- The representing vectors on the orbit span of `x`. -/
def oppositeRep (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (a : orbitSpan x) : σ.Space :=
  representingVector represent μ (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)

/-- The compact values `f_x(k)` of the opposite intertwiner. -/
def oppositeValue (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) : σ.Space :=
  compactValue (oppositeRep represent μ x) k

theorem continuous_oppositeValue
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    Continuous (oppositeValue represent μ x) :=
  continuous_compactValue (oppositeRep represent μ x)

variable [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

section Hyp

variable (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
  (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
  (hB : OppositeRadicalXiMajorantStatement R)
  (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
  (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
include hA hR hσ hB hν hK

theorem representingVector_spec
    (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    representingVector represent μ a ∈ leviHC P σ ∧ ∀ w ∈ leviHC P σ,
      ⟪w, representingVector represent μ a⟫_ℂ = scalarIntegral represent μ a 1 w := by
  have h : ∃ y ∈ leviHC P σ, ∀ w ∈ leviHC P σ, ⟪w, y⟫_ℂ = scalarIntegral represent μ a 1 w :=
    exists_representing represent μ hA hR hσ hB hν hK (x := a) ⟨a, mem_orbitSpan_self a⟩
  unfold representingVector
  split_ifs
  exact h.choose_spec

theorem oppositeRep_mem (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (a : orbitSpan x) : oppositeRep represent μ x a ∈ leviHC P σ :=
  (representingVector_spec represent μ hA hR hσ hB hν hK _).1

theorem oppositeRep_inner (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (a : orbitSpan x) (w : σ.Space) (hw : w ∈ leviHC P σ) :
    ⟪w, oppositeRep represent μ x a⟫_ℂ = scalarIntegral represent μ a 1 w :=
  (representingVector_spec represent μ hA hR hσ hB hν hK _).2 w hw

theorem oppositeValue_mem (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) : oppositeValue represent μ x k ∈ leviHC P σ := by
  unfold oppositeValue
  exact compactValue_mem _ (oppositeRep_mem represent μ hA hR hσ hB hν hK x) k

/-- `f_x(k)` represents the scalar integrals at `k` against `K ∩ M`-finite vectors. -/
theorem inner_oppositeValue (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) {w : σ.Space} (hw : w ∈ leviHC P σ) :
    ⟪w, oppositeValue represent μ x k⟫_ℂ = scalarIntegral represent μ x k w := by
  unfold oppositeValue
  exact inner_compactValue represent μ _ hR hσ hB hν hK
    (oppositeRep_inner represent μ hA hR hσ hB hν hK x) k hw

/-- `f_x(k)` represents the scalar integral at `k` against `σ(m) z` for `z` `K ∩ M`-finite. -/
theorem inner_action_oppositeValue
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) (m : P.zeroLeviSubgroup) {z : σ.Space} (hz : z ∈ leviFinite P σ) :
    ⟪σ.action m z, oppositeValue represent μ x k⟫_ℂ =
      scalarIntegral represent μ x k (σ.action m z) := by
  unfold oppositeValue
  exact (scalarIntegral_action_eq represent μ _ hA hR hσ hB hν hK
    (oppositeRep_mem represent μ hA hR hσ hB hν hK x)
    (oppositeRep_inner represent μ hA hR hσ hB hν hK x) k m hz).symm

/-- `f_x(k)` is the only `K ∩ M`-finite vector representing the scalar integrals at `k`. -/
theorem eq_oppositeValue (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) {v : σ.Space} (hv : v ∈ leviHC P σ)
    (h : ∀ w ∈ leviHC P σ, ⟪w, v⟫_ℂ = scalarIntegral represent μ x k w) :
    v = oppositeValue represent μ x k :=
  eq_of_inner_leviHC hv (oppositeValue_mem represent μ hA hR hσ hB hν hK x k) fun w hw => by
    rw [h w hw, inner_oppositeValue represent μ hA hR hσ hB hν hK x k hw]

theorem oppositeValue_mul (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) (c : P.zeroLevi.maximalCompact) :
    oppositeValue represent μ x (k * toCompact c) =
      σ.action ((c : P.zeroLeviSubgroup))⁻¹ (oppositeValue represent μ x k) := by
  unfold oppositeValue
  exact compactValue_mul represent μ _ hA hR hσ hB hν hK
    (oppositeRep_mem represent μ hA hR hσ hB hν hK x)
    (oppositeRep_inner represent μ hA hR hσ hB hν hK x) k c

theorem oppositeValue_add (x x' : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) :
    oppositeValue represent μ (x + x') k =
      oppositeValue represent μ x k + oppositeValue represent μ x' k := by
  symm
  refine eq_oppositeValue represent μ hA hR hσ hB hν hK _ k
    (add_mem (oppositeValue_mem represent μ hA hR hσ hB hν hK x k)
      (oppositeValue_mem represent μ hA hR hσ hB hν hK x' k)) fun w hw => ?_
  rw [inner_add_right, inner_oppositeValue represent μ hA hR hσ hB hν hK x k hw,
    inner_oppositeValue represent μ hA hR hσ hB hν hK x' k hw, scalarIntegral, scalarIntegral,
    scalarIntegral, ← integral_add (integrable_inner_apply_mul represent hR hσ hB hν hK
      (mem_orbitSpan_self x) (mem_leviFinite_of_mem hw) μ _)
      (integrable_inner_apply_mul represent hR hσ hB hν hK
      (mem_orbitSpan_self x') (mem_leviFinite_of_mem hw) μ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only [map_add, Submodule.coe_add, Pi.add_apply, inner_add_right]

theorem oppositeValue_smul (t : ℂ)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (k : R.maximalCompact) :
    oppositeValue represent μ (t • x) k = t • oppositeValue represent μ x k := by
  symm
  refine eq_oppositeValue represent μ hA hR hσ hB hν hK _ k
    (Submodule.smul_mem _ t (oppositeValue_mem represent μ hA hR hσ hB hν hK x k))
    fun w hw => ?_
  rw [inner_smul_right, inner_oppositeValue represent μ hA hR hσ hB hν hK x k hw, scalarIntegral,
    scalarIntegral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, inner_smul_right]

/-- `K`-equivariance: `f_{k₀ x}(k) = f_x(k₀⁻¹ k)`. -/
theorem oppositeValue_kAction (k₀ : R.maximalCompact)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (k : R.maximalCompact) :
    oppositeValue represent μ (harishChandraKAction R _ k₀ x) k =
      oppositeValue represent μ x (k₀⁻¹ * k) := by
  symm
  refine eq_oppositeValue represent μ hA hR hσ hB hν hK _ k
    (oppositeValue_mem represent μ hA hR hσ hB hν hK x _) fun w hw => ?_
  rw [inner_oppositeValue represent μ hA hR hσ hB hν hK x _ hw,
    scalarIntegral_action represent μ hK]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]

/-- **The scalar opposite intertwining formula** for a smooth vector of the opposite induction
whose restriction to `K` is `f_x`. -/
theorem inner_eq_integral {F' : G → σ.Space}
    (hF' : F' ∈ P.opposite.normalizedInductionSmooth σ ν)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hF'K : ∀ k : R.maximalCompact, F' k = oppositeValue represent μ x k) (g : G)
    {z : σ.Space} (hz : z ∈ leviFinite P σ) :
    ⟪z, F' g⟫_ℂ = ∫ n, ⟪z, (represent x).1 (g * (n : G))⟫_ℂ ∂μ := by
  have hσu := isUnitary_of_tempered hσ
  obtain ⟨k, s, n, hn, rfl⟩ := exists_compact_levi_opposite (P := P) g
  obtain ⟨c, hc, hmap⟩ : ∃ c : P.coverNbar (MonoidHom.id G) ≃ₜ P.coverNbar (MonoidHom.id G),
      (∀ n, (c n : G) = (s : G)⁻¹ * n * s) ∧
        Measure.map c μ = ENNReal.ofReal (Real.exp (-2 * P.rho (P.splitCoord s))) • μ := by
    obtain rfl := BorelSpace.measurable_eq (α := P.coverNbar (MonoidHom.id G))
    exact hA P μ inferInstance s
  rw [inner_opposite_apply_mul hσu hF' (k : G) s hn z, hF'K k,
    inner_action_oppositeValue represent μ hA hR hσ hB hν hK x k _ hz,
    integral_inner_apply_mul_levi_mul hσu (represent x).2 μ s c hc hmap (k : G) ⟨n, hn⟩ z]
  rfl

end Hyp

end Langlands.RealReductive.TemperedOpposite
