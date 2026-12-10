import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.TemperedXi
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.XiSquareWeightIntegrableStatement
import Langlands.Representation.RealReductive.HilbertRepresentationTransport
import Langlands.Representation.Archimedean.InvariantPairingRepresentability
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroStatement
import Langlands.Representation.RealReductive.TemperedLpXiProof
import Langlands.Representation.RealReductive.UnitaryGlobalizationProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-!
# The pairing of a discrete series with a tempered representation on `⁰G`

For representations `π` and `τ` of a group `H` with a right invariant measure `μ`, the
pairing `B(y, u) = ∫ ⟪x, π(g) y⟫ ⟪τ(g) u, v⟫ dμ(g)` is invariant under right translation and,
on the Harish-Chandra modules of a real reductive group, under the Lie algebra. When `π` and
`τ` are unitary, irreducible and admissible, a nonzero such pairing forces `π` and `τ` to be
unitarily equivalent (`exists_linearIsometryEquiv_of_pairingForm_ne_zero`). Applied on `⁰G`,
this shows that an irreducible tempered representation whose regular character has a nonzero
pairing with the normalized inverse coefficient of a discrete series is itself a discrete
series (`isDiscreteSeries_of_integral_ne_zero`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

section RightDerivative

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- **The integral of a right derivative vanishes.** Let `μ` be right invariant, `F` and `D`
integrable, `D` continuous, and let `D(g γ(t))` be the derivative of `s ↦ F(g γ(s))` at `t`.
Then `∫ D dμ = 0`: integrate `F(g γ(1)) - F(g γ(0)) = ∫₀¹ D(g γ(t)) dt` over `g` and exchange
the integrals; each `t` contributes `∫ D dμ` by right invariance. -/
theorem integral_eq_zero_of_hasDerivAt_mul_right {μ : Measure H} [μ.IsMulRightInvariant]
    [SFinite μ] {F D : H → ℂ} {γ : ℝ → H} (hγ : Continuous γ) (hF : Integrable F μ)
    (hD : Integrable D μ) (hDc : Continuous D)
    (hderiv : ∀ (g : H) (t : ℝ), HasDerivAt (fun s => F (g * γ s)) (D (g * γ t)) t) :
    ∫ g, D g ∂μ = 0 := by
  have hcont : ∀ g : H, Continuous fun t : ℝ => D (g * γ t) := fun g =>
    hDc.comp (continuous_const.mul hγ)
  have hftc : ∀ g : H, (∫ t in (0 : ℝ)..1, D (g * γ t)) = F (g * γ 1) - F (g * γ 0) :=
    fun g => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv g t)
      ((hcont g).intervalIntegrable 0 1)
  have hleft : ∫ g, (∫ t in (0 : ℝ)..1, D (g * γ t)) ∂μ = 0 := by
    simp_rw [hftc]
    rw [integral_sub (hF.comp_mul_right (γ 1)) (hF.comp_mul_right (γ 0)),
      integral_mul_right_eq_self F (γ 1), integral_mul_right_eq_self F (γ 0), sub_self]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (g : H) (t : ℝ) => D (g * γ t))
      (μ.prod ν) :=
    (hDc.comp (continuous_fst.mul (hγ.comp continuous_snd))).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun (g : H) (t : ℝ) => D (g * γ t)) (μ.prod ν) := by
    refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · exact hD.comp_mul_right (γ t)
    · have hconst : (fun t : ℝ => ∫ g, ‖Function.uncurry (fun (g : H) (t : ℝ) => D (g * γ t))
          (g, t)‖ ∂μ) = fun _ => ∫ g, ‖D g‖ ∂μ := by
        funext t
        exact integral_mul_right_eq_self (fun g => ‖D g‖) (γ t)
      rw [hconst]
      have : IsFiniteMeasure ν := by
        dsimp [ν]
        exact isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
      exact integrable_const _
  have hswap := integral_integral_swap hint
  have hright : ∫ g, (∫ t in (0 : ℝ)..1, D (g * γ t)) ∂μ = ∫ g, D g ∂μ := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    change ∫ g, ∫ t, D (g * γ t) ∂ν ∂μ = _
    rw [hswap]
    simp_rw [integral_mul_right_eq_self D]
    simp [ν]
  rw [← hright, hleft]

end RightDerivative

section Pairing

universe uH w w'

variable {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : HilbertRepresentation.{uH, w} H) (τ : HilbertRepresentation.{uH, w'} H)

/-- The product `⟪x, π(g) y⟫ ⟪τ(g) u, v⟫` of a coefficient of `π` and the conjugate of a
coefficient of `τ`. -/
def pairingIntegrand (x y : π.Space) (u v : τ.Space) (g : H) : ℂ :=
  ⟪x, π.action g y⟫_ℂ * ⟪τ.action g u, v⟫_ℂ

variable {π τ}

omit [IsTopologicalGroup H] in
theorem continuous_inner_action_right (x y : π.Space) : Continuous fun g : H => ⟪x, π.action g y⟫_ℂ :=
  continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))

omit [IsTopologicalGroup H] in
theorem continuous_pairingIntegrand (x y : π.Space) (u v : τ.Space) :
    Continuous (pairingIntegrand π τ x y u v) :=
  (continuous_inner_action_right x y).mul
    ((τ.continuous_action.comp (continuous_id.prodMk continuous_const)).inner continuous_const)

omit [IsTopologicalGroup H] in
theorem pairingIntegrand_mul_right (x y : π.Space) (u v : τ.Space) (g k : H) :
    pairingIntegrand π τ x y u v (g * k) =
      pairingIntegrand π τ x (π.action k y) (τ.action k u) v g := by
  simp only [pairingIntegrand, map_mul, mul_apply_eq_comp]

variable [MeasurableSpace H] [BorelSpace H]

/-- **Invariance of the pairing under right translation.** -/
theorem integral_pairingIntegrand_action {μ : Measure H} [μ.IsMulRightInvariant]
    (x y : π.Space) (u v : τ.Space) (k : H) :
    ∫ g, pairingIntegrand π τ x (π.action k y) (τ.action k u) v g ∂μ =
      ∫ g, pairingIntegrand π τ x y u v g ∂μ := by
  simp_rw [← pairingIntegrand_mul_right]
  exact integral_mul_right_eq_self (pairingIntegrand π τ x y u v) k

/-- **Infinitesimal invariance of the pairing.** If `y'` and `u'` are the derivatives of `y`
and `u` along the curve `γ`, in the sense that `F (π(γ(s)) y)` has derivative `F (π(γ(t)) y')`
at every `t` for every continuous functional `F`, and the three integrands are integrable,
then `∫ ⟪x, π(g) y'⟫ ⟪τ(g) u, v⟫ + ∫ ⟪x, π(g) y⟫ ⟪τ(g) u', v⟫ = 0`. -/
theorem integral_pairingIntegrand_add_eq_zero {μ : Measure H} [μ.IsMulRightInvariant]
    [SFinite μ] {γ : ℝ → H} (hγ : Continuous γ) {x y y' : π.Space} {u u' v : τ.Space}
    (hy : ∀ (F : π.Space →L[ℂ] ℂ) (t : ℝ),
      HasDerivAt (fun s => F (π.action (γ s) y)) (F (π.action (γ t) y')) t)
    (hu : ∀ (F : τ.Space →L[ℂ] ℂ) (t : ℝ),
      HasDerivAt (fun s => F (τ.action (γ s) u)) (F (τ.action (γ t) u')) t)
    (hint : Integrable (pairingIntegrand π τ x y u v) μ)
    (hint₁ : Integrable (pairingIntegrand π τ x y' u v) μ)
    (hint₂ : Integrable (pairingIntegrand π τ x y u' v) μ) :
    ∫ g, pairingIntegrand π τ x y' u v g ∂μ + ∫ g, pairingIntegrand π τ x y u' v g ∂μ = 0 := by
  rw [← integral_add hint₁ hint₂]
  refine integral_eq_zero_of_hasDerivAt_mul_right hγ hint (hint₁.add hint₂)
    ((continuous_pairingIntegrand x y' u v).add (continuous_pairingIntegrand x y u' v))
    fun g t => ?_
  have h₁ := hy ((innerSL ℂ x).comp (π.action g)) t
  have h₂ := (hu ((innerSL ℂ v).comp (τ.action g)) t).star
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h₁ h₂
  have h := h₁.mul h₂
  convert h using 1
  · funext s
    simp only [Pi.mul_apply, pairingIntegrand, map_mul, mul_apply_eq_comp]
    rw [← inner_conj_symm (τ.action g (τ.action (γ s) u)) v, starRingEnd_apply]
  · simp only [pairingIntegrand, map_mul, mul_apply_eq_comp]
    rw [← inner_conj_symm (τ.action g (τ.action (γ t) u)) v,
      ← inner_conj_symm (τ.action g (τ.action (γ t) u')) v]
    simp only [starRingEnd_apply]

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
theorem pairingIntegrand_add_left (x y y' : π.Space) (u v : τ.Space) (g : H) :
    pairingIntegrand π τ x (y + y') u v g =
      pairingIntegrand π τ x y u v g + pairingIntegrand π τ x y' u v g := by
  simp only [pairingIntegrand, map_add, inner_add_right, add_mul]

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
theorem pairingIntegrand_smul_left (c : ℂ) (x y : π.Space) (u v : τ.Space) (g : H) :
    pairingIntegrand π τ x (c • y) u v g = c * pairingIntegrand π τ x y u v g := by
  simp only [pairingIntegrand, map_smul, inner_smul_right, mul_assoc]

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
theorem pairingIntegrand_add_mid (x y : π.Space) (u u' v : τ.Space) (g : H) :
    pairingIntegrand π τ x y (u + u') v g =
      pairingIntegrand π τ x y u v g + pairingIntegrand π τ x y u' v g := by
  simp only [pairingIntegrand, map_add, inner_add_left, mul_add]

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
theorem pairingIntegrand_smul_mid (c : ℂ) (x y : π.Space) (u v : τ.Space) (g : H) :
    pairingIntegrand π τ x y (c • u) v g =
      starRingEnd ℂ c * pairingIntegrand π τ x y u v g := by
  simp only [pairingIntegrand, map_smul, inner_smul_left]
  ring

/-- **The pairing as a sesquilinear form.** For linear maps `ι₁ : V → π.Space` and
`ι₂ : W → τ.Space` such that all the integrands are integrable, the pairing
`B(y, u) = ∫ ⟪x, π(g) ι₁ y⟫ ⟪τ(g) ι₂ u, v⟫ dμ(g)` is linear in `y` and conjugate linear
in `u`. -/
def pairingForm {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ι₁ : V →ₗ[ℂ] π.Space) (ι₂ : W →ₗ[ℂ] τ.Space) (x : π.Space) (v : τ.Space)
    (μ : Measure H) (hint : ∀ (y : V) (u : W), Integrable (pairingIntegrand π τ x (ι₁ y) (ι₂ u) v) μ) :
    V →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun y u => ∫ g, pairingIntegrand π τ x (ι₁ y) (ι₂ u) v g ∂μ)
    (fun y y' u => by
      simp only [map_add, pairingIntegrand_add_left]
      exact integral_add (hint y u) (hint y' u))
    (fun c y u => by
      simp only [map_smul, pairingIntegrand_smul_left, RingHom.id_apply, smul_eq_mul]
      exact integral_const_mul c _)
    (fun y u u' => by
      simp only [map_add, pairingIntegrand_add_mid]
      exact integral_add (hint y u) (hint y u'))
    (fun c y u => by
      simp only [map_smul, pairingIntegrand_smul_mid, smul_eq_mul]
      exact integral_const_mul _ _)

omit [IsTopologicalGroup H] [BorelSpace H] in
theorem pairingForm_apply {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ι₁ : V →ₗ[ℂ] π.Space) (ι₂ : W →ₗ[ℂ] τ.Space) (x : π.Space) (v : τ.Space)
    (μ : Measure H) (hint : ∀ (y : V) (u : W), Integrable (pairingIntegrand π τ x (ι₁ y) (ι₂ u) v) μ)
    (y : V) (u : W) :
    pairingForm ι₁ ι₂ x v μ hint y u = ∫ g, pairingIntegrand π τ x (ι₁ y) (ι₂ u) v g ∂μ :=
  rfl

end Pairing

section Integrability

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]

/-- **A rapidly decreasing function times a `Ξ`-bounded function is integrable.** If
`Ξ² (1 + σ)^{-r}` is integrable, `f₁` has finite seminorm `ν_r(f₁) = sup |f₁| Ξ⁻¹ (1 + σ)^r` and
`|f₂| ≤ C Ξ`, then `f₁ f₂` is integrable: `|f₁ f₂| ≤ ν_r(f₁) C Ξ² (1 + σ)^{-r}`. -/
theorem integrable_mul_of_nu_ne_top_of_norm_le {μ : Measure H} {Ξ σ : H → ℝ}
    (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 ≤ σ g) {r : ℝ}
    (hXi : Integrable (fun g => Ξ g ^ 2 * (1 + σ g) ^ (-r)) μ) {f₁ f₂ : H → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hν : HarishChandraSchwartz.nu Ξ σ r f₁ ≠ ⊤)
    {C : ℝ} (hC : ∀ g, ‖f₂ g‖ ≤ C * Ξ g) :
    Integrable (fun g => f₁ g * f₂ g) μ := by
  refine Integrable.mono' (hXi.const_mul ((HarishChandraSchwartz.nu Ξ σ r f₁).toReal * C))
    (hf₁.mul hf₂).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  have h₁ := HarishChandraSchwartz.norm_le_of_nu hΞ hσ hν g
  have hA : 0 ≤ (HarishChandraSchwartz.nu Ξ σ r f₁).toReal * (Ξ g * (1 + σ g) ^ (-r)) :=
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (hΞ g).le (Real.rpow_nonneg (by linarith [hσ g]) _))
  rw [norm_mul]
  calc ‖f₁ g‖ * ‖f₂ g‖
      ≤ ((HarishChandraSchwartz.nu Ξ σ r f₁).toReal * (Ξ g * (1 + σ g) ^ (-r))) * (C * Ξ g) :=
        mul_le_mul h₁ (hC g) (norm_nonneg _) hA
    _ = (HarishChandraSchwartz.nu Ξ σ r f₁).toReal * C * (Ξ g ^ 2 * (1 + σ g) ^ (-r)) := by
        ring

end Integrability

section HarishChandraPairing

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The pure tensors `1 ⊗ Y` span the complexified Lie algebra over `ℂ`. -/
theorem span_range_one_tmul_eq_top (R : RealReductiveGroup 𝔸 G) :
    Submodule.span ℂ (Set.range fun Y : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun X => ?_
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
    have h : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨Y, rfl⟩)
  | add X Z hX hZ => exact Submodule.add_mem _ hX hZ

variable [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v, w₁} G} {τ : HilbertRepresentation.{v, w₂} G}
  {ρπ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {ρτ : Representation ℂ R.maximalCompact (harishChandraSpace R τ.toFrechet)}
  {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ.toFrechet)}
  {μ : Measure G} {x : π.Space} {v : τ.Space}

/-- **`K`-invariance of the pairing of Harish-Chandra modules**, from the right invariance
of `μ`. -/
theorem pairingForm_hcSubtype_kAction (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hτ : IsHarishChandraModuleOf R τ.toFrechet ρτ dτ) [μ.IsMulRightInvariant]
    (hint : ∀ (y : harishChandraSpace R π.toFrechet) (u : harishChandraSpace R τ.toFrechet),
      Integrable (pairingIntegrand π τ x (hcSubtype R π y) (hcSubtype R τ u) v) μ)
    (k : R.maximalCompact) (y : harishChandraSpace R π.toFrechet)
    (u : harishChandraSpace R τ.toFrechet) :
    pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint (ρπ k y) (ρτ k u) =
      pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint y u := by
  rw [pairingForm_apply, pairingForm_apply, hcSubtype_apply, hcSubtype_apply, hπ.1 k y,
    hτ.1 k u]
  exact integral_pairingIntegrand_action x _ _ v (k : G)

/-- **Infinitesimal invariance of the pairing of Harish-Chandra modules**:
`B(dπ(1 ⊗ Y) y, u) + B(y, dτ(1 ⊗ Y) u) = 0`, by differentiating along `exp (s • Y)`. -/
theorem pairingForm_hcSubtype_lie (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hτ : IsHarishChandraModuleOf R τ.toFrechet ρτ dτ) [μ.IsMulRightInvariant] [SFinite μ]
    (hint : ∀ (y : harishChandraSpace R π.toFrechet) (u : harishChandraSpace R τ.toFrechet),
      Integrable (pairingIntegrand π τ x (hcSubtype R π y) (hcSubtype R τ u) v) μ)
    (Y : R.lieAlgebra) (y : harishChandraSpace R π.toFrechet)
    (u : harishChandraSpace R τ.toFrechet) :
    pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) y) u +
      pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint y (dτ ((1 : ℂ) ⊗ₜ[ℝ] Y) u) =
        0 := by
  rw [pairingForm_apply, pairingForm_apply]
  exact integral_pairingIntegrand_add_eq_zero (γ := fun s : ℝ => R.exp (s • Y))
    ((RealReductiveGroup.continuous_exp (R := R)).comp (continuous_id.smul continuous_const))
    (fun F t => hasDerivAt_matrixCoeff_exp hπ F Y y t)
    (fun F t => hasDerivAt_matrixCoeff_exp hτ F Y u t)
    (hint y u) (hint _ u) (hint y _)

/-- **A nonzero invariant pairing gives a unitary equivalence.** Let `π` and `τ` be unitary,
irreducible and admissible, with Harish-Chandra modules `(ρπ, dπ)` and `(ρτ, dτ)`, and let `μ` be
right invariant. If the pairing `B(y, u) = ∫ ⟪x, π(g) y⟫ ⟪τ(g) u, v⟫ dμ(g)` of the
Harish-Chandra spaces is defined and nonzero, then `π` and `τ` are unitarily equivalent.
The pairing is represented as `B(y, u) = ⟪u, S y⟫` by a `(𝔤, K)`-intertwiner `S`, which is
bijective by irreducibility, carries the inner product of `τ` to a positive multiple `c` of
that of `π` by Schur's lemma, and `c^{-1/2} S` extends to a unitary equivalence by uniqueness
of unitary globalizations. -/
theorem exists_linearIsometryEquiv_of_pairingForm_ne_zero
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hτ : IsHarishChandraModuleOf R τ.toFrechet ρτ dτ) [μ.IsMulRightInvariant] [SFinite μ]
    (hUπ : π.IsUnitary) (hUτ : τ.IsUnitary)
    (hadmπ : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hadmτ : Archimedean.IsAdmissible τ.action R.maximalCompact)
    (hirrπ : π.IsIrreducible) (hirrτ : τ.IsIrreducible)
    (hint : ∀ (y : harishChandraSpace R π.toFrechet) (u : harishChandraSpace R τ.toFrechet),
      Integrable (pairingIntegrand π τ x (hcSubtype R π y) (hcSubtype R τ u) v) μ)
    (hB : pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint ≠ 0) :
    ∃ U : π.Space ≃ₗᵢ[ℂ] τ.Space,
      ∀ (g : G) (y : π.Space), U (π.action g y) = τ.action g (U y) := by
  let B := pairingForm (hcSubtype R π) (hcSubtype R τ) x v μ hint
  have hGKπ := isIrreducibleGKModule_of_isHarishChandraModuleOf hadmπ hirrπ hπ
  have hGKτ := isIrreducibleGKModule_of_isHarishChandraModuleOf hadmτ hirrτ hτ
  have hAπ := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmπ hπ
  have hAτ := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmτ hτ
  let b₁ := hilbertForm hUπ hπ.1
  let b₂ := hilbertForm hUτ hτ.1
  obtain ⟨S, hS, hSK⟩ := InvariantPairing.exists_intertwiner_of_invariantPositiveForm ρπ ρτ b₂ B
    (fun k y u => pairingForm_hcSubtype_kAction hπ hτ hint k y u) hAτ hπ.2.2.1 hπ.2.2.2.1
    hτ.2.2.1
  let s : Set R.complexLieAlgebra := Set.range fun Y : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y
  have hs : Submodule.span ℂ s = ⊤ := span_range_one_tmul_eq_top R
  have hSs : ∀ X ∈ s, ∀ y, S (dπ X y) = dτ X (S y) := by
    rintro _ ⟨Y, rfl⟩ y
    exact InvariantPairing.intertwines_lie_of_form_eq b₂ dπ dτ B S hS _
      (fun y u => pairingForm_hcSubtype_lie hπ hτ hint Y y u) (hilbertForm_skew hUτ hτ Y) y
  have hSL := InvariantPairing.intertwines_of_span_eq_top S hs hSs
  have hS0 : S ≠ 0 := by
    intro h0
    refine hB (LinearMap.ext fun y => LinearMap.ext fun u => ?_)
    rw [hS y u, h0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    simpa using InvariantPairing.form_smul_right b₂ u 0 0
  have hinj := InvariantPairing.injective_of_isIrreducibleGKModule hGKπ S hSK hSL hS0
  have hsurj := InvariantPairing.surjective_of_isIrreducibleGKModule hGKτ S hSK hSL hS0
  obtain ⟨c, hc, hform⟩ := InvariantPairing.exists_pos_form_eq_of_intertwiner b₁ b₂ hGKπ hAπ
    hπ.2.2.1 hπ.2.2.2.1 s hs (by rintro _ ⟨Y, rfl⟩; exact hilbertForm_skew hUπ hπ Y)
    (by rintro _ ⟨Y, rfl⟩; exact hilbertForm_skew hUτ hτ Y) S hSK hSs hinj
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.2 hc).ne'
  have ha2 : (c : ℂ) * (starRingEnd ℂ a * a) = 1 := by
    rw [ha, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne', Complex.ofReal_one]
  let e₂ : harishChandraSpace R π.toFrechet ≃ₗ[ℂ] harishChandraSpace R τ.toFrechet :=
    (LinearEquiv.smulOfNeZero ℂ _ a ha0).trans (LinearEquiv.ofBijective S ⟨hinj, hsurj⟩)
  have he₂ : ∀ y, e₂ y = S (a • y) := fun y => rfl
  have h₁ : IsUnitaryGlobalization' R ρπ dπ b₁ π (LinearEquiv.refl ℂ _) :=
    ⟨hUπ, fun k y => hπ.1 k y, fun Y y => hπ.2.1 Y y, fun y y' => rfl⟩
  have h₂ : IsUnitaryGlobalization' R ρπ dπ b₁ τ e₂ := by
    refine ⟨hUτ, fun k y => ?_, fun Y y => ?_, fun y y' => ?_⟩
    · rw [he₂, he₂, ← map_smul, hSK]
      exact hτ.1 k _
    · rw [he₂, he₂, ← map_smul, hSL]
      exact hτ.2.1 Y _
    · rw [he₂, he₂]
      change b₂.inner (S (a • y)) (S (a • y')) = b₁.inner y y'
      rw [hform]
      change (c : ℂ) * ⟪hcSubtype R π (a • y), hcSubtype R π (a • y')⟫_ℂ =
        ⟪hcSubtype R π y, hcSubtype R π y'⟫_ℂ
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
      linear_combination (⟪hcSubtype R π y, hcSubtype R π y'⟫_ℂ) * ha2
  obtain ⟨U, hU, -⟩ := exists_linearIsometryEquiv_of_isUnitaryGlobalization' R
    unitaryGlobalization.{u, v, max w₁ w₂} hπ.2.2 hAπ
    (isFinitelyGeneratedGKModule_of_isIrreducibleGKModule hGKπ) (hilbertForm_skew hUπ hπ) h₁ h₂
  exact ⟨U, hU⟩

end HarishChandraPairing

section FiniteSpan

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficients `g ↦ ⟪a, A(g) c⟫` with `a` and `c` in a finite-dimensional subspace `W`
lie in a finite-dimensional space of functions: expanding `a` and `c` in a basis `e` of `W`, each
is a combination of the finitely many functions `g ↦ ⟪e_i, A(g) e_j⟫`. -/
theorem exists_finiteDimensional_coefficients (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (A : X → E →L[ℂ] E) :
    ∃ M : Submodule ℂ (X → ℂ), FiniteDimensional ℂ M ∧
      ∀ a ∈ W, ∀ c ∈ W, (fun g => ⟪a, A g c⟫_ℂ) ∈ M := by
  let e := Module.finBasis ℂ W
  let φ : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W) → X → ℂ :=
    fun ij g => ⟪(e ij.1 : E), A g (e ij.2 : E)⟫_ℂ
  refine ⟨Submodule.span ℂ (Set.range φ),
    FiniteDimensional.span_of_finite ℂ (Set.finite_range φ), fun a ha c hc => ?_⟩
  set α := e.repr ⟨a, ha⟩
  set β := e.repr ⟨c, hc⟩
  have hA : ∑ i, α i • (e i : E) = a := by
    have h := congrArg Subtype.val (e.sum_repr ⟨a, ha⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
    exact h
  have hC : ∑ j, β j • (e j : E) = c := by
    have h := congrArg Subtype.val (e.sum_repr ⟨c, hc⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
    exact h
  have hfun : (fun g => ⟪a, A g c⟫_ℂ) =
      ∑ i, ∑ j, (starRingEnd ℂ (α i) * β j) • φ (i, j) := by
    funext g
    rw [← hA, ← hC]
    simp only [sum_inner, inner_sum, map_sum, map_smul, inner_smul_left, inner_smul_right,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

end FiniteSpan

section ZeroGroup

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

omit [IsTopologicalGroup G] in
theorem action_action_inv (π : HilbertRepresentation.{v, w} G) (g : G) (z : π.Space) :
    π.action g (π.action g⁻¹ z) = z := by
  have h := congrArg (fun T : π.Space →L[ℂ] π.Space => T z) (map_mul π.action g g⁻¹)
  simpa using h.symm

theorem inner_action_inv_right {π : HilbertRepresentation.{v, w} G}
    (hU : IsUnitaryOnZeroGroup R π) (g : R.zeroGroup) (y z : π.Space) :
    ⟪y, π.action (g : G)⁻¹ z⟫_ℂ = ⟪π.action (g : G) y, z⟫_ℂ := by
  have h := hU g y (π.action (g : G)⁻¹ z)
  rw [action_action_inv] at h
  exact h.symm

theorem inner_action_inv_left {π : HilbertRepresentation.{v, w} G}
    (hU : IsUnitaryOnZeroGroup R π) (g : R.zeroGroup) (y z : π.Space) :
    ⟪π.action (g : G)⁻¹ y, z⟫_ℂ = ⟪y, π.action (g : G) z⟫_ℂ := by
  have h := hU g (π.action (g : G)⁻¹ y) z
  rw [action_action_inv] at h
  exact h.symm

theorem inner_action_inv_right_of_mem_maximalCompact {π : HilbertRepresentation.{v, w} G}
    (hU : IsUnitaryOnZeroGroup R π) (k : R.maximalCompact) (y z : π.Space) :
    ⟪y, π.action (k : G)⁻¹ z⟫_ℂ = ⟪π.action (k : G) y, z⟫_ℂ :=
  inner_action_inv_right hU ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ y z

/-- **The translates of a normalized inverse coefficient span a finite-dimensional space.**
For `x` a `K`-finite vector of a representation unitary on `⁰G`, the functions
`g ↦ b(k₁ g k₂)`, `k₁, k₂ ∈ K`, where `b(g) = d ⟪x, π(g⁻¹) x⟫`, are the coefficients
`d ⟪π(k₂) x, π(g⁻¹) π(k₁⁻¹) x⟫` of vectors of the finite-dimensional span of `π(K) x`. -/
theorem finiteDimensional_span_translates_normalizedInverseCoefficient
    {π : HilbertRepresentation.{v, w} G} (hU : IsUnitaryOnZeroGroup R π) {x : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) (d : ℝ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : R.maximalCompact × R.maximalCompact => fun g : R.zeroGroup =>
        R.normalizedInverseCoefficient π x d
          (Subgroup.inclusion R.maximalCompact_le_zeroGroup k.1 * g *
            Subgroup.inclusion R.maximalCompact_le_zeroGroup k.2))) := by
  let W := Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    linearRepresentation π.action (k : G) x)
  have : FiniteDimensional ℂ W := hx
  obtain ⟨M, hM, hmem⟩ := exists_finiteDimensional_coefficients W
    (fun g : R.zeroGroup => π.action (g : G)⁻¹)
  refine Submodule.finiteDimensional_of_le (S₂ := M) (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨k₁, k₂⟩, rfl⟩
  have hk₂ : π.action (k₂ : G) x ∈ W := Submodule.subset_span ⟨k₂, rfl⟩
  have hk₁ : π.action ((k₁⁻¹ : R.maximalCompact) : G) x ∈ W := Submodule.subset_span ⟨k₁⁻¹, rfl⟩
  have heq : (fun g : R.zeroGroup => R.normalizedInverseCoefficient π x d
      (Subgroup.inclusion R.maximalCompact_le_zeroGroup k₁ * g *
        Subgroup.inclusion R.maximalCompact_le_zeroGroup k₂)) =
      (d : ℂ) • fun g : R.zeroGroup =>
        ⟪π.action (k₂ : G) x, π.action (g : G)⁻¹ (π.action ((k₁⁻¹ : R.maximalCompact) : G) x)⟫_ℂ := by
    funext g
    simp only [RealReductiveGroup.normalizedInverseCoefficient, Pi.smul_apply, smul_eq_mul]
    refine congrArg ((d : ℂ) * ·) ?_
    rw [← inner_action_inv_right_of_mem_maximalCompact hU k₂]
    simp only [Subgroup.coe_mul, Subgroup.coe_inclusion, mul_inv_rev, map_mul,
      mul_apply_eq_comp, InvMemClass.coe_inv]
  show _ ∈ (M : Set (R.zeroGroup → ℂ))
  dsimp only
  rw [heq]
  exact M.smul_mem _ (hmem _ hk₂ _ hk₁)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- **Integrability of the pairing integrand on `⁰G`.** For `K`-finite `x, y` in a discrete
series `π` and `K`-finite `u, v` in a representation `τ` with the `Ξ` bound,
`g ↦ ⟪x, π(g) y⟫ ⟪τ(g) u, v⟫` is integrable: the first factor is bounded by
`ν_r Ξ (1 + σ)^{-r}` for every `r ≥ 0` (S6.7), the second by `C Ξ`, and
`Ξ² (1 + σ)^{-r}` is integrable for large `r` (`XiSquareWeightIntegrableStatement`). -/
theorem integrable_pairingIntegrand_restrict
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hXi : XiSquareWeightIntegrableStatement R)
    (hR : R.IsInnerType) (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup)
    (hμ : μ.IsHaarMeasure) (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ) (hχc : Continuous χ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (χ a : ℂ) • y)
    {τ : HilbertRepresentation.{v, w'} G} (hτ : IsTemperedXi R τ dI) {x y : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    {u v : τ.Space} (hu : u ∈ kFiniteVectors (linearRepresentation τ.action) R.maximalCompact)
    (hv : v ∈ kFiniteVectors (linearRepresentation τ.action) R.maximalCompact) :
    Integrable (pairingIntegrand (π.restrict R.zeroGroup) (τ.restrict R.zeroGroup) x y u v) μ := by
  obtain ⟨r₀, hr₀⟩ := hXi dI μ hμ
  have hν := hdecay hR dI μ hμ π χ hπ hDS hχc hχ x hx y hy (max r₀ 0) (le_max_right _ _)
  obtain ⟨C, hC⟩ := IsTemperedXi.exists_norm_coefficient_le hτ hv hu
  exact integrable_mul_of_nu_ne_top_of_norm_le
    (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi_pos dI (g : G))
    (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G)) (hr₀ _ (le_max_left _ _))
    (continuous_inner_action_right (π := π.restrict R.zeroGroup) x y)
    (((τ.restrict R.zeroGroup).continuous_action.comp
      (continuous_id.prodMk continuous_const)).inner continuous_const)
    hν.ne (fun g => (norm_inner_symm _ _).trans_le (hC g))

/-- The integral of `b(g) ⟪w, τ(g) w⟫` is `d` times the pairing integral
`∫ ⟪x, π(g) x⟫ ⟪τ(g) w, w⟫`: substitute `g ↦ g⁻¹` (`μ` is inversion invariant on `⁰G`) and use
the unitarity of `τ` on `⁰G`. -/
theorem integral_normalizedInverseCoefficient_mul_inner (hR : R.IsInnerType)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v, w} G)
    {τ : HilbertRepresentation.{v, w'} G} (hUτ : IsUnitaryOnZeroGroup R τ) (x : π.Space)
    (d : ℝ) (w₀ : τ.Space) :
    ∫ g, R.normalizedInverseCoefficient π x d g * ⟪w₀, τ.action (g : G) w₀⟫_ℂ ∂μ =
      (d : ℂ) * ∫ g, pairingIntegrand (π.restrict R.zeroGroup) (τ.restrict R.zeroGroup)
        x x w₀ w₀ g ∂μ := by
  have := R.isInvInvariant_zeroGroup_haar hR μ
  rw [← integral_const_mul, ← integral_inv_eq_self
    (fun g => R.normalizedInverseCoefficient π x d g * ⟪w₀, τ.action (g : G) w₀⟫_ℂ) μ]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [RealReductiveGroup.normalizedInverseCoefficient, pairingIntegrand,
    HilbertRepresentation.restrict_action_apply, InvMemClass.coe_inv, inv_inv]
  rw [inner_action_inv_right hUτ g w₀ w₀]
  exact mul_assoc _ _ _

/-- **A unitary equivalence on `⁰G` with a discrete series gives a discrete series.** If `τ` is
unitary on `⁰G` and unitarily equivalent on `⁰G` to a discrete series `π`, its `K`-finite
coefficients are `K`-finite coefficients of `π`, hence square integrable. -/
theorem isDiscreteSeries_of_linearIsometryEquiv {μ : Measure R.zeroGroup}
    {π : HilbertRepresentation.{v, w} G} {τ : HilbertRepresentation.{v, w'} G}
    (hDS : IsDiscreteSeries R π μ) (hUτ : IsUnitaryOnZeroGroup R τ)
    (U : π.Space ≃ₗᵢ[ℂ] τ.Space)
    (hU : ∀ (g : R.zeroGroup) (y : π.Space), U (π.action (g : G) y) = τ.action (g : G) (U y)) :
    IsDiscreteSeries R τ μ := by
  have hUs : ∀ (g : R.zeroGroup) (z : τ.Space),
      U.symm (τ.action (g : G) z) = π.action (g : G) (U.symm z) := by
    intro g z
    rw [U.symm_apply_eq, hU, LinearIsometryEquiv.apply_symm_apply]
  have hK : ∀ z ∈ kFiniteVectors (linearRepresentation τ.action) R.maximalCompact,
      U.symm z ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact := by
    intro z hz
    rw [mem_kFiniteVectors_iff] at hz ⊢
    let L : τ.Space →ₗ[ℂ] π.Space := U.symm.toLinearEquiv.toLinearMap
    have hfun : (fun k : R.maximalCompact => linearRepresentation π.action (k : G) (U.symm z)) =
        L ∘ fun k : R.maximalCompact => linearRepresentation τ.action (k : G) z := by
      funext k
      exact (hUs ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ z).symm
    rw [hfun, Set.range_comp, Submodule.span_image]
    infer_instance
  refine ⟨hUτ, fun v hv w hw => ?_⟩
  have heq : (fun g : R.zeroGroup => ⟪v, τ.action (g : G) w⟫_ℂ) =
      fun g : R.zeroGroup => ⟪U.symm v, π.action (g : G) (U.symm w)⟫_ℂ := by
    funext g
    rw [← hUs, LinearIsometryEquiv.inner_map_map]
  rw [heq]
  exact hDS.2 _ (hK v hv) _ (hK w hw)

/-- **S13.2 (b) on `⁰G`.** If the pairing `∫ b Θ` of the normalized inverse coefficient `b` of
an irreducible discrete series `π` with the character `Θ` of an irreducible tempered `τ` with
the same split character is nonzero, then `τ` is a discrete series. -/
theorem isDiscreteSeries_of_integral_ne_zero
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hI5 : TemperedCharacterTraceOrderZeroStatement.{u, v, w'} R)
    (hXi : XiSquareWeightIntegrableStatement R)
    (hR : R.IsInnerType) (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup)
    (hμ : μ.IsHaarMeasure) (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (τ : HilbertRepresentation.{v, w'} G) (Θ : R.zeroGroup → ℂ)
    (hτ : τ.IsIrreducible) (htemp : IsTempered R τ μ)
    (hχτ : ∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    (hΘ : IsRegularCharacterFunction τ χ μ Θ)
    (hne : ∫ g, R.normalizedInverseCoefficient π x d g * Θ g ∂μ ≠ 0) :
    IsDiscreteSeries R τ μ := by
  have hxK := hx.1
  have hx1 := hx.2.1
  have hadmτ := R.isAdmissible_of_isIrreducible_of_scalar hR τ hτ htemp.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχτ
  have hτXi : IsTemperedXi R τ dI := (temperedLpXi 𝔸 G R hR μ hμ dI τ hτ hadmτ).1 htemp
  obtain ⟨-, n, vv, -, -, hvK, -, hsum⟩ := hI5 hR dI μ hμ τ χ Θ hτ htemp hχτ hΘ
    (R.normalizedInverseCoefficient π x d) (continuous_normalizedInverseCoefficient π x d)
    (finiteDimensional_span_translates_normalizedInverseCoefficient hDS.1 hxK d)
    (fun s hs => nu_normalizedInverseCoefficient_lt_top hdecay hR dI μ hμ π χ hπ hDS hχ hx s hs)
  rw [hsum] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have : μ.IsHaarMeasure := hμ
  rw [integral_normalizedInverseCoefficient_mul_inner hR μ π htemp.1 x d] at hi
  have hB0 := right_ne_zero_of_mul hi
  have hirrπ' := R.isIrreducible_restrict_zeroGroup hR π hπ (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  have hirrτ' := R.isIrreducible_restrict_zeroGroup hR τ hτ (fun a => (↑((χ a)⁻¹) : ℂ)) hχτ
  have hUπ' := R.isUnitary_restrict_zeroGroup π hDS.1
  have hUτ' := R.isUnitary_restrict_zeroGroup τ htemp.1
  have hadmπ' := (R.zeroReductive hR).isAdmissible_of_isIrreducible_isUnitary
    (π.restrict R.zeroGroup) hirrπ' hUπ'
  have hadmτ' := (R.zeroReductive hR).isAdmissible_of_isIrreducible_isUnitary
    (τ.restrict R.zeroGroup) hirrτ' hUτ'
  have hHCπ : x ∈ harishChandraSpace (R.zeroReductive hR) (π.restrict R.zeroGroup).toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors (R.zeroReductive hR) (π.restrict R.zeroGroup).toFrechet
      hadmπ']
    exact (R.mem_kFiniteVectors_restrict_iff hR π x).2 hxK
  have hHCτ : vv i ∈
      harishChandraSpace (R.zeroReductive hR) (τ.restrict R.zeroGroup).toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors (R.zeroReductive hR) (τ.restrict R.zeroGroup).toFrechet
      hadmτ']
    exact (R.mem_kFiniteVectors_restrict_iff hR τ (vv i)).2 (hvK i)
  have hint : ∀ (y : harishChandraSpace (R.zeroReductive hR) (π.restrict R.zeroGroup).toFrechet)
      (u : harishChandraSpace (R.zeroReductive hR) (τ.restrict R.zeroGroup).toFrechet),
      Integrable (pairingIntegrand (π.restrict R.zeroGroup) (τ.restrict R.zeroGroup) x
        (hcSubtype (R.zeroReductive hR) (π.restrict R.zeroGroup) y)
        (hcSubtype (R.zeroReductive hR) (τ.restrict R.zeroGroup) u) (vv i)) μ :=
    fun y u => integrable_pairingIntegrand_restrict hdecay hXi hR dI μ hμ π χ⁻¹ hπ hDS
      (continuous_inv_of_action_eq_smul π χ hχ hx1) (fun a y => by rw [hχ, MonoidHom.inv_apply])
      hτXi hxK ((R.mem_kFiniteVectors_restrict_iff hR π _).1 y.2.1)
      ((R.mem_kFiniteVectors_restrict_iff hR τ _).1 u.2.1) (hvK i)
  have := R.isMulRightInvariant_zeroGroup_haar hR μ
  have : SFinite μ := by
    let := R.locallyCompactSpace_zeroGroup
    let := R.secondCountableTopology_zeroGroup
    infer_instance
  have hB : pairingForm (hcSubtype (R.zeroReductive hR) (π.restrict R.zeroGroup))
      (hcSubtype (R.zeroReductive hR) (τ.restrict R.zeroGroup)) x (vv i) μ hint ≠ 0 := by
    intro h0
    apply hB0
    have h := congrArg (fun B => B ⟨x, hHCπ⟩ ⟨vv i, hHCτ⟩) h0
    exact h
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_pairingForm_ne_zero
    (isHarishChandraModuleOf_harishChandra (R.zeroReductive hR) (π.restrict R.zeroGroup).toFrechet)
    (isHarishChandraModuleOf_harishChandra (R.zeroReductive hR) (τ.restrict R.zeroGroup).toFrechet)
    hUπ' hUτ' hadmπ' hadmτ' hirrπ' hirrτ' hint hB
  exact isDiscreteSeries_of_linearIsometryEquiv hDS htemp.1 U fun g y => hU g y

end ZeroGroup

end Langlands.RealReductive
