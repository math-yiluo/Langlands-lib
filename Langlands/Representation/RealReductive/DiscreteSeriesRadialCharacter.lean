import Langlands.Representation.RealReductive.LimitCompactCartanLocalTrace

/-! # The right central derivative of the discrete series character formula -/

noncomputable section

open Filter MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
open RealReductiveGroup Langlands.Analysis.SmoothCartesianGerm

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}

set_option maxHeartbeats 1000000 in
/-- On the regular compact Cartan the Weyl alternating formula forces the
right central derivative of any local representative. -/
theorem FullSliceCharacterTest.rightEvaluation_of_discreteSeriesFormula
    [ConnectedSpace G] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hpos : R.positiveRootsOfForm 𝔱 lam = Δ) {Θ : R.zeroGroup → ℂ}
    (hformula : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    {h₀ : R.zeroGroup = ⊤} {g : R.zeroGroup} (hg : (g : G) ∈ R.compactCartanSubgroup 𝔱)
    (hb : R.IsRegular (g : G)) (t : FullSliceCharacterTest h₀ Θ (g : G))
    (hf : IsConjugationInvariantNear (t.test : G → ℂ) (g : G)) (z : R.envelopingCenter) :
    rightEnvelopingEvaluation (g : G) t.test (R.expChartEnvelopingEquiv z.val) =
      R.compactCartanCentralCharacter h𝔱 hΔ lam z * Θ g := by
  classical
  have hformula' := (R.isDiscreteSeriesCharacterFormula_iff 𝔱 lam Θ).mp hformula
  rw [hpos] at hformula'
  obtain ⟨ξ, d, ζ, -, hdiff, hζ, hΘ⟩ := hformula'
  have hsystem := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hsystem
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₀ hX₀
  let b : R.compactCartanSubgroup 𝔱 := ⟨g, hg⟩
  let W := R.compactWeylGroup 𝔱
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  let : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let : Fintype W := Fintype.ofFinite W
  let n (w : W) : N := w.out
  have hn_rep (w : W) : (QuotientGroup.mk (n w) : W) = w := Quotient.out_eq' w
  let hn (w : W) := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 (n w)
  have hdiff' (w : W) : R.IsCharacterDifferential 𝔱 (ξ w)
      (R.cartanConjForms (hn w) lam - rho Δ) := by
    have hfor := (compactCartanCharacterData R 𝔱 h𝔱).2.1 (n w) (n w).property
    have hinv : ∀ X ∈ 𝔱, R.adjoint (n w : G)⁻¹ X ∈ 𝔱 :=
      (compactCartanCharacterData R 𝔱 h𝔱).2.1 ((n w)⁻¹ : N) ((n w)⁻¹ : N).property
    have h := (hdiff (n w) hfor hinv).1
    rwa [hn_rep w, R.weylAct_eq_cartanConjForms hinv (hn w) lam] at h
  let ν (w : W) := R.cartanConjForms (hn w) lam
  let q := (Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2
  let κ (w : W) := (-1 : ℂ) ^ q * d w * (ξ w b : ℂ)
  have hloc : Tendsto (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) (𝓝 0) (𝓝 (b : G)) := by
    have hc : Continuous (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) :=
      continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
    simpa only [R.cartanSlice_zero, mul_one] using (hc.continuousAt (x := (0 : 𝔱))).tendsto
  have hexp : ∀ᶠ y in 𝓝 (0 : 𝔱), (t.test : G → ℂ) ((b : G) * R.cartanSlice 𝔱 y) =
      ∑ w : W, geometricExponential
        ((R.cartanSliceForm 𝔱 (ν w - rho Δ)).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => B.adjointEigenvalue h𝔱 b i) (κ w) y := by
    filter_upwards [hloc.eventually (t.neighborhood.isOpen.mem_nhds t.mem_neighborhood)] with y hy
    have hy' := t.subset_regular hy
    let s (y : 𝔱) : R.compactCartanSubgroup 𝔱 :=
      ⟨R.cartanSlice 𝔱 y, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱.1 y⟩
    let c := b * s y
    let g : R.zeroGroup := ⟨c, R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan h𝔱
      (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱 c.property)⟩
    let p := ∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 c i)
    have hp : p = ∏ᶠ α ∈ Δ, (1 - (ζ α c : ℂ)) := by
      rw [hΔX₀]
      exact B.prod_negativeFactors_eq h𝔱 c (fun α => (ζ α c : ℂ))
        (fun α hα => hζ α (hΔX₀ ▸ hα) c)
    have hchar := hΘ g c.property hy'
    change Θ g * (∏ᶠ α ∈ Δ, (1 - (ζ α c : ℂ))) =
      (-1 : ℂ) ^ q * ∑ᶠ w : W, d w * (ξ w c : ℂ) at hchar
    rw [← hp, finsum_eq_sum_of_fintype] at hchar
    replace hchar := (eq_div_iff (B.prod_negativeFactors_ne_zero h𝔱 c hy')).2 hchar
    have he : (R.fullSliceEquiv h₀).symm ((b : G) * R.cartanSlice 𝔱 y) = g :=
      (R.fullSliceEquiv h₀).symm_apply_apply g
    rw [t.eqOn hy, Function.comp_apply, he, hchar, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hξy : (ξ w c : ℂ) = (ξ w b : ℂ) *
        Complex.exp ((R.cartanConjForms (hn w) lam - rho Δ) y) := by
      rw [show c = b * s y from rfl, map_mul, Units.val_mul, hdiff' w y (s y) rfl]
    simp only [geometricExponential, κ, ν, hξy, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, R.cartanSliceForm_apply_equiv,
      B.cartanSliceRootForm_eq, LinearMap.liftBaseChange_tmul, one_smul,
      ← B.adjointEigenvalue_mul_slice, Finset.prod_inv_distrib]
    change _ = _ * p⁻¹
    ring
  have hr := B.rightEnvelopingEvaluation_mul_prod_negativeFactors h𝔱 hΔ hΔX₀ b hb t.test hf ν κ hexp z
  apply mul_right_cancel₀ (B.prod_negativeFactors_ne_zero h𝔱 b hb)
  rw [hr, mul_assoc]
  have hp := B.prod_negativeFactors_eq h𝔱 b (fun α => (ζ α b : ℂ))
    (fun α hα => hζ α (hΔX₀ ▸ hα) b)
  rw [← hΔX₀] at hp
  rw [hp, hΘ g hg hb, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ν, κ, b, q, R.compactCartanCentralCharacter_cartanConjForms R.isInnerType_of_connectedSpace h𝔱 hΔ (hn w), mul_assoc]

end Langlands.RealReductive
