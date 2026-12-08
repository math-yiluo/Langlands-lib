import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneFourier
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneChart

/-!
# Regularized integrals of adjacent singleton swaps

For size-one blocks whose compact-finite vectors satisfy the fixed
character condition `v(g) = χ_a(g) v(1)` for chosen characters `χ_a`
with exponents `e_a`, set `u = s_i − s_j + e_i − e_j` for adjacent
`i`, `j`. At each compact evaluation of a family with fixed compact
restriction, the standard swap integral converges for `Re(u) > 0`, and
its product with the reciprocal Gamma regularizer (depending on `u`,
and in the complex case on the two weights modulo two) extends from
that region to an entire function of the inducing parameters.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape MeasureTheory Set
open RealSwapLandingRankOne
open ComplexUnitary (chartCompact swapRadial)
open ComplexRankOneChart (negateUnitary negateUnitary_toUnits weightParity weightParity_sign)
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

/-- The standard integral kernel for the adjacent swap of singleton blocks. -/
def adjacentSwapIntegrand (F : Type) [RCLike F] (i j : Fin n)
    (f : Langlands.GeneralLinear n F → ℂ) (g : Langlands.GeneralLinear n F)
    (x : InversionCoordinates (singletons n) (Equiv.swap i j) → F) : ℂ :=
  f ((weylRepresentative F (singletons n) (Equiv.swap i j))⁻¹ *
    inversionRadical F (singletons n) (Equiv.swap i j) x * g)

private theorem adjacentSwapIntegrand_integral {F : Type} [RCLike F] [MeasurableSpace F]
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : Measure F)
    (f : Langlands.GeneralLinear n F → ℂ) (g : Langlands.GeneralLinear n F)
    (h : Integrable (fun z => f (adjacentSignedChart F i j (by omega) z * g)) μ) :
    Integrable (adjacentSwapIntegrand F i j f g) (Measure.pi fun _ => μ) ∧
      ∫ x, adjacentSwapIntegrand F i j f g x ∂(Measure.pi fun _ => μ) =
        ∫ z, f (adjacentSignedChart F i j (by omega) z * g) ∂μ := by
  let := adjacentSwapCoordinatesUnique hij
  let e := MeasurableEquiv.funUnique (InversionCoordinates (singletons n) (Equiv.swap i j)) F
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ :=
    measurePreserving_adjacentSwapCoordinate F hij μ
  have hfun : adjacentSwapIntegrand F i j f g =
      (fun z => f (adjacentSignedChart F i j (by omega) z * g)) ∘ e := by
    funext x
    simp only [adjacentSwapIntegrand, Function.comp_apply,
      inv_weyl_mul_inversionRadical_adjacent F hij]
    rfl
  rw [hfun]
  exact ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr h,
    he.integral_comp' (fun z => f (adjacentSignedChart F i j (by omega) z * g))⟩

private theorem real_chartJacobian (u : ℂ) {θ : ℝ} (hθ : 0 < Real.sin θ) (a : ℂ) :
    ((Real.sin θ ^ 2)⁻¹ : ℝ) • ((Real.sin θ : ℂ) ^ (u + 1) * a) =
      (Real.sin θ : ℂ) ^ (u - 1) * a := by
  let S : ℂ := Real.sin θ
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hbase : (((Real.sin θ ^ 2)⁻¹ : ℝ) : ℂ) = S ^ (-(2 : ℂ)) := by
    rw [Complex.cpow_neg, show S ^ (2 : ℂ) = S ^ (2 : ℕ) from Complex.cpow_natCast S 2]
    simp [S]
  rw [Complex.real_smul, hbase, ← mul_assoc, ← Complex.cpow_add _ _ hS]
  congr 2
  ring

/-- A sine-power formula for the real signed chart identifies its integral over
the inversion coordinates with the angle integral, scaled by the Haar measure. -/
theorem real_adjacentSwapIntegral_eq_angleIntegral
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    (f : Langlands.GeneralLinear n ℝ → ℂ) (g : Langlands.GeneralLinear n ℝ) (u : ℂ)
    (hchart : ∀ θ ∈ Ioo 0 Real.pi,
      f (adjacentSignedChart ℝ i j (by omega) (cotan θ) * g) =
        (Real.sin θ : ℂ) ^ (u + 1) * f (blockRotation n i θ * g))
    (hW : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
      f (blockRotation n i θ * g)) (Ioo 0 Real.pi)) :
    Integrable (adjacentSwapIntegrand ℝ i j f g) (Measure.pi fun _ => μ.measure) ∧
      ∫ x, adjacentSwapIntegrand ℝ i j f g x ∂(Measure.pi fun _ => μ.measure) =
        (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) *
          ∫ θ in Ioo 0 Real.pi, (Real.sin θ : ℂ) ^ (u - 1) * f (blockRotation n i θ * g) := by
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  let V := fun z : ℝ => f (adjacentSignedChart ℝ i j (by omega) z * g)
  let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * f (blockRotation n i θ * g)
  have hVW (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : ((Real.sin θ ^ 2)⁻¹ : ℝ) • V (cotan θ) = W θ := by
    dsimp only [V, W]
    rw [hchart θ hθ]
    exact real_chartJacobian u (sin_pos_of_mem_Ioo hθ) _
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_cotan (sin_pos_of_mem_Ioo hθ).ne').hasDerivWithinAt)
    cotan_injOn V
  rw [cotan_image, integrableOn_univ] at hj
  have hV : Integrable V := hj.mpr (hW.congr_fun (fun θ hθ => by
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (hVW θ hθ).symm) measurableSet_Ioo)
  have hvw : (∫ z, V z) = ∫ θ in Ioo 0 Real.pi, W θ := by
    rw [integral_eq_integral_cotan]
    exact setIntegral_congr_fun measurableSet_Ioo hVW
  have hVμ : Integrable V μ.measure := by
    rw [hμ]
    exact hV.smul_measure_nnreal
  obtain ⟨hI, hI_eq⟩ := adjacentSwapIntegrand_integral hij μ.measure f g hVμ
  refine ⟨hI, ?_⟩
  change (∫ x, adjacentSwapIntegrand ℝ i j f g x ∂(Measure.pi fun _ => μ.measure)) =
    (c : ℂ) * ∫ θ in Ioo 0 Real.pi, W θ
  rw [hI_eq, hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  exact congrArg ((c : ℂ) * ·) hvw

/-- An entire regularization of the real angle integral gives an entire
regularization of the corresponding compact evaluation of the swap integral. -/
theorem exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    (f : ∀ s : Fin n → ℂ, inducedKFinite π s)
    (hflat : ∀ (s : Fin n → ℂ) (k : unitaryCompact ℝ n), (f s).val k.val = (f 0).val k.val)
    (k : Matrix.unitaryGroup (Fin n) ℝ) (r : ℂ → ℂ)
    {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hEq : ∀ u, 0 < u.re →
      let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
        (f 0).val (blockRotation n i θ * Unitary.toUnits k)
      IntegrableOn W (Ioo 0 Real.pi) ∧ H u = r u * ∫ θ in Ioo 0 Real.pi, W θ) :
    let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
    ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re →
      let I := adjacentSwapIntegrand ℝ i j (f s).val (Unitary.toUnits k)
      Integrable I (Measure.pi fun _ => μ.measure) ∧
        G s = r (u s) *
          ∫ x, I x ∂(Measure.pi fun _ => μ.measure) := by
  let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
  let g : Langlands.GeneralLinear n ℝ := Unitary.toUnits k
  let φ := fun θ : ℝ => (f 0).val (blockRotation n i θ * g)
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)
  have hu : Differentiable ℂ u := by fun_prop
  change ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re → _
  refine ⟨fun s => (c : ℂ) * H (u s), (hH.comp hu).const_mul _, fun s hs => ?_⟩
  let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u s - 1) * φ θ
  obtain ⟨hW, hH_eq⟩ : IntegrableOn W (Ioo 0 Real.pi) ∧
      H (u s) = r (u s) * ∫ θ in Ioo 0 Real.pi, W θ :=
    hEq (u s) hs
  have hWfun : (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u s - 1) *
      (f s).val (blockRotation n i θ * g)) = W := by
    funext θ
    have hk : blockRotation n i θ * g ∈ unitaryCompact ℝ n :=
      (unitaryCompact ℝ n).mul_mem (blockRotation_mem_unitaryCompact n i θ) k.2
    exact congrArg ((Real.sin θ : ℂ) ^ (u s - 1) * ·) (hflat s ⟨_, hk⟩)
  obtain ⟨hI, hI_eq⟩ := real_adjacentSwapIntegral_eq_angleIntegral hij μ (f s).val g (u s)
    (fun θ hθ => eval_adjacentSignedChart_real d hχ hij (f s) g (sin_pos_of_mem_Ioo hθ))
    (hWfun.symm ▸ hW)
  refine ⟨hI, ?_⟩
  change (c : ℂ) * H (u s) = r (u s) *
    ∫ x, adjacentSwapIntegrand ℝ i j (f s).val g x ∂(Measure.pi fun _ => μ.measure)
  rw [hH_eq, hI_eq, hWfun]
  ring

/-- Each compact evaluation of the real adjacent-swap integral, multiplied by
its reciprocal Gamma regularizer, continues to an entire function. -/
theorem exists_differentiable_real_adjacentSwapIntegral
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    (f : ∀ s : Fin n → ℂ, inducedKFinite π s)
    (hflat : ∀ (s : Fin n → ℂ) (k : unitaryCompact ℝ n), (f s).val k.val = (f 0).val k.val)
    (k : Matrix.unitaryGroup (Fin n) ℝ) :
    let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
    ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re →
      let I := adjacentSwapIntegrand ℝ i j (f s).val (Unitary.toUnits k)
      Integrable I (Measure.pi fun _ => μ.measure) ∧
        G s = RealRankOneMoments.chartRegularizer (u s) *
          ∫ x, I x ∂(Measure.pi fun _ => μ.measure) := by
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  obtain ⟨D, hD⟩ := RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors hp
    (f 0).2.1.1.continuous (f 0).2.2
  have hφ : (fun θ : ℝ => (f 0).val (blockRotation n i θ * Unitary.toUnits k)) ∈
      RealBlockFourierFinite.trigPoly D := hD (Unitary.toUnits k) k.2
  obtain ⟨H, hH, hEq⟩ := RealRankOneFourier.exists_differentiable_trigPolyIntegral hφ
  exact exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral d hχ hij μ f hflat k
    RealRankOneMoments.chartRegularizer hH hEq

private theorem blockU_negateUnitary_toUnits (hij : (j : ℕ) = (i : ℕ) + 1)
    (hp : (i : ℕ) + 2 ≤ n) (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    Unitary.toUnits (ComplexBlock.blockU i hp (negateUnitary k)) =
      Iwasawa.diagonalUnits (adjacentDiagonal ℂ i j (-1) (-1)) *
        Unitary.toUnits (ComplexBlock.blockU i hp k) := by
  have h0 : ComplexBlock.pos i hp 0 = i := by
    apply Fin.ext
    simp [ComplexBlock.pos_val]
  have h1 : ComplexBlock.pos i hp 1 = j := by
    apply Fin.ext
    simpa [ComplexBlock.pos_val] using hij.symm
  have ha : ComplexBlock.blockDiag i hp (fun _ => (-1 : ℂˣ)) =
      adjacentDiagonal ℂ i j (-1) (-1) := by
    funext a
    simp [ComplexBlock.blockDiag, adjacentDiagonal, h0, h1]
  rw [← ComplexBlock.block_toUnits, negateUnitary_toUnits, map_mul,
    ComplexBlock.block_diagonalUnits, ComplexBlock.block_toUnits, ha]

/-- Each compact evaluation of the complex adjacent-swap integral, multiplied by
its parity-dependent reciprocal Gamma regularizer, continues to an entire function. -/
theorem exists_differentiable_complex_adjacentSwapIntegral
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℂ)
    (f : ∀ s : Fin n → ℂ, inducedKFinite π s)
    (hflat : ∀ (s : Fin n → ℂ) (k : unitaryCompact ℂ n), (f s).val k.val = (f 0).val k.val)
    (k : Matrix.unitaryGroup (Fin n) ℂ) :
    let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
    ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re →
      let I := adjacentSwapIntegrand ℂ i j (f s).val (Unitary.toUnits k)
      Integrable I (Measure.pi fun _ => μ.measure) ∧
        G s = ComplexRankOneMoments.chartRegularizer (weightParity (d i) (d j)) (u s) *
          ∫ x, I x ∂(Measure.pi fun _ => μ.measure) := by
  let u := fun s : Fin n → ℂ => s i - s j + (d i).exponent - (d j).exponent
  let g : Langlands.GeneralLinear n ℂ := Unitary.toUnits k
  have hp : (i : ℕ) + 2 ≤ n := by omega
  have hne : i ≠ j := by omega
  let w := inducedRep π 0 k (f 0)
  let φ := ComplexBlock.restrictLin i hp w.val
  have hcont : Continuous φ := (ComplexBlock.contMDiff_restrictLin i hp w.2.1.1).continuous
  have hfin := ComplexBlock.restrictLin_mem_kFiniteVectors i hp w.2.2
  obtain ⟨P, hP⟩ := UnitaryFinitePolynomial.exists_mvPolynomial_of_mem_kFiniteVectors
    hcont hfin 1
  simp only [one_mul] at hP
  have hφ (x : Matrix.unitaryGroup (Fin 2) ℂ) :
      φ (Unitary.toUnits x) = (f 0).val (Unitary.toUnits (ComplexBlock.blockU i hp x) * g) := by
    change w.val (ComplexBlock.block i hp (Unitary.toUnits x)) = _
    rw [ComplexBlock.block_toUnits]
    rfl
  let parity := weightParity (d i) (d j)
  have hsign (z : ℂ) :
      MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (negateUnitary (chartCompact z))) P =
        (-1 : ℂ) ^ parity *
          MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) P := by
    rw [← hP, ← hP, hφ, hφ, blockU_negateUnitary_toUnits hij hp, mul_assoc,
      inducedKFinite_apply_diagonalUnits (complexSingletonChar d) hχ,
      complex_adjacentDiagonal_neg_character d 0 hne, weightParity_sign]
  obtain ⟨H, hH, hEq⟩ := ComplexRankOneChart.exists_differentiable_compactChartIntegral_of_polynomial
    P parity (ComplexRankOneChart.weightParity_lt_two _ _) hsign
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℂ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hu : Differentiable ℂ u := by fun_prop
  change ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ s, 0 < (u s).re → _
  refine ⟨fun s => (c : ℂ) * H (u s), (hH.comp hu).const_mul _, fun s hs => ?_⟩
  let V := fun z : ℂ => (f s).val (adjacentSignedChart ℂ i j hne z * g)
  have heval (z : ℂ) :
      V z = swapRadial (u s) z * MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) P := by
    have hk : Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g ∈ unitaryCompact ℂ n :=
      (unitaryCompact ℂ n).mul_mem (ComplexBlock.blockU i hp (chartCompact z)).2 k.2
    have he := hflat s ⟨_, hk⟩
    change (f s).val (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g) = _ at he
    dsimp only [V]
    rw [eval_adjacentSignedChart_complex d hχ hij hp, he, ← hP, hφ]
  have hcon := hEq (u s) hs
  simp_rw [← heval] at hcon
  have hVμ : Integrable V μ.measure := by
    rw [hμ]
    exact hcon.1.smul_measure_nnreal
  obtain ⟨hI, hI_eq⟩ := adjacentSwapIntegrand_integral hij μ.measure (f s).val g hVμ
  refine ⟨hI, ?_⟩
  change (c : ℂ) * H (u s) = ComplexRankOneMoments.chartRegularizer parity (u s) *
    ∫ x, adjacentSwapIntegrand ℂ i j (f s).val g x ∂(Measure.pi fun _ => μ.measure)
  rw [hcon.2, hI_eq, hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  change _ = _ * ((c : ℂ) * ∫ z, V z)
  ring

end Langlands.NormalizedIntertwining.Archimedean
