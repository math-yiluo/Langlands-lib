import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialDensityChart
import Langlands.Shimura.Unitary.SignatureBoostExponentialChart
import Langlands.Shimura.Unitary.SignatureBoostGram
import Langlands.Shimura.Unitary.SignatureBoostStandardHaar

/-!
# Trace normalization of Haar measure in boost coordinates

Lebesgue measure in the real and imaginary cross-block coordinates,
times two compact measures at trace scale one, has exponential density
scale \(2^{-pq}\) on \(U(p,q)\).
-/

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open Matrix Langlands.LinearLieGroup
open scoped Topology ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

section CrossMeasure

variable {m k : ℕ}

local notation "C" => Matrix (Fin m) (Fin k) ℂ
local notation "J" => Fin m × Fin k × Fin 2
local notation "bC" => Complex.basisOneI.matrix (Fin m) (Fin k)

/-- Lebesgue measure in the real and imaginary matrix entry coordinates. -/
def signatureBoostCrossMeasure [MeasurableSpace C] : Measure C :=
  Measure.map (bC).equivFunL.symm (volume : Measure (J → ℝ))

instance isAddHaarMeasure_signatureBoostCrossMeasure [MeasurableSpace C] [BorelSpace C] :
    (signatureBoostCrossMeasure (m := m) (k := k)).IsAddHaarMeasure :=
  (bC).equivFunL.symm.isAddHaarMeasure_map _

private theorem crossBox_real [MeasurableSpace C] [BorelSpace C] {ε : ℝ} (hε : 0 < ε) :
    (signatureBoostCrossMeasure (m := m) (k := k)).real ((bC).equivFun.symm '' ball 0 ε) =
      (2 * ε) ^ Fintype.card J := by
  have he : MeasurableEmbedding ((bC).equivFunL.symm : (J → ℝ) → C) :=
    (bC).equivFunL.symm.toHomeomorph.measurableEmbedding
  rw [measureReal_def, signatureBoostCrossMeasure, he.map_apply]
  change (volume ((bC).equivFun.symm ⁻¹' ((bC).equivFun.symm '' ball 0 ε))).toReal = _
  rw [Set.preimage_image_eq _ (bC).equivFun.symm.injective, Real.volume_pi_ball _ hε,
    ENNReal.toReal_ofReal (pow_nonneg (by positivity) _)]

end CrossMeasure

private theorem mem_basisBox_iff {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis I ℝ M) {x : M} {ε : ℝ} (hε : 0 < ε) :
    x ∈ b.equivFun.symm '' ball 0 ε ↔ ∀ i, |b.repr x i| < ε := by
  rw [b.equivFun.image_symm_eq_preimage, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff hε]
  rfl

private theorem image_reindex_basisBox {I K M : Type*} [Fintype I] [Fintype K]
    [AddCommGroup M] [Module ℝ M] (b : Module.Basis I ℝ M) (e : I ≃ K) {ε : ℝ} (hε : 0 < ε) :
    (b.reindex e).equivFun.symm '' ball 0 ε = b.equivFun.symm '' ball 0 ε := by
  ext x
  simp only [mem_basisBox_iff _ hε, Module.Basis.repr_reindex_apply]
  constructor
  · intro h i
    simpa using h (e i)
  · intro h i
    exact h (e.symm i)

private theorem basisBox_prod {I J M N : Type*} [Fintype I] [Fintype J] [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] (b : Module.Basis I ℝ M) (c : Module.Basis J ℝ N)
    {ε : ℝ} (hε : 0 < ε) :
    (b.prod c).equivFun.symm '' ball 0 ε =
      (b.equivFun.symm '' ball 0 ε) ×ˢ (c.equivFun.symm '' ball 0 ε) := by
  ext x
  simp only [Set.mem_prod, mem_basisBox_iff _ hε, Sum.forall,
    Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

variable {n r : ℕ}

local notation "p" => min n r
local notation "q" => n - min n r
local notation "Q" => Fin p × Fin q × Fin 2
local notation "Cross" => Matrix (Fin p) (Fin q) ℂ
local notation "Mat" k:max => Matrix (Fin k) (Fin k) ℂ
local notation "Lie" k:max s:max => skewCommutant (signatureAdjoint k s) (1 : Mat k)
local notation "U" k:max => signatureUnitary k k
local notation "K" k:max => unitaryGroup (Fin k) ℂ
local notation "Skew" k:max => skewAdjoint.submodule ℝ (Mat k)
local notation "G" => signatureUnitary n r
local notation "expModel" k:max s:max => isExpLieAlgebra_signatureUnitary k s
local notation "traceForm" k:max s:max => (LinearMap.BilinForm.restrict (matrixRealTraceForm k) (Lie k s))
local notation "eK" k:max => definiteSignatureUnitaryEquiv k
local notation "eLie" k:max => (LinearEquiv.ofEq _ _ (signatureSkewCommutant_definite k))
local notation "Ψ" => signatureBoostStandardTrivialization (n := n) (r := r)

private local instance (m k : ℕ) : SecondCountableTopology (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℂ))

private theorem map_real_compactBox {m d : ℕ}
    [MeasurableSpace (U m)] [BorelSpace (U m)] [MeasurableSpace (K m)] [BorelSpace (K m)]
    (μ : Measure (U m)) (b : Module.Basis (Fin d) ℝ (Lie m m)) (ε : ℝ) :
    (μ.map (eK m)).real
      (unitarySkewExp m '' ((b.map (eLie m)).equivFun.symm '' ball 0 ε)) =
      μ.real ((expModel m m).exponentialBox b ε) := by
  have hE : MeasurableEmbedding (eK m) := (eK m).toHomeomorph.measurableEmbedding
  have he (X : Lie m m) :
      unitarySkewExp m ((eLie m) X) = (eK m) ((expModel m m).expG X) := by
    apply Subtype.ext
    rw [unitarySkewExp_val, definiteSignatureUnitaryEquiv_val]
    rfl
  have hcomp : unitarySkewExp m ∘ (b.map (eLie m)).equivFun.symm =
      eK m ∘ (expModel m m).expG ∘ b.equivFun.symm := by
    funext x
    rw [Module.Basis.map_equivFun]
    exact he (b.equivFun.symm x)
  rw [← Set.image_comp, hcomp, Set.image_comp, measureReal_def, hE.map_apply,
    Set.preimage_image_eq _ (eK m).injective]
  rfl

private theorem toMatrix_traceForm {I : Type*} [Fintype I] [DecidableEq I] {m s : ℕ}
    (b : Module.Basis I ℝ (Lie m s)) :
    LinearMap.BilinForm.toMatrix b (traceForm m s) =
      Matrix.of (fun i j => (trace ((b i).val * (b j).val)).re) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- In the usual complex cross-block coordinates the flat measure times
trace-normalized compact Haar has trace scale \(2^{-pq}\). -/
theorem hasExponentialDensity_signatureBoostStandardHaarMeasure
    [MeasurableSpace Cross] [BorelSpace Cross]
    [MeasurableSpace (U p)] [BorelSpace (U p)] [MeasurableSpace (U q)] [BorelSpace (U q)]
    [MeasurableSpace (K p)] [BorelSpace (K p)] [MeasurableSpace (K q)] [BorelSpace (K q)]
    [MeasurableSpace G] [BorelSpace G]
    (μPos : Measure (U p)) (μNeg : Measure (U q)) [μPos.IsHaarMeasure] [μNeg.IsHaarMeasure]
    (hPos : (expModel p p).HasExponentialDensity μPos (traceForm p p) 1)
    (hNeg : (expModel q q).HasExponentialDensity μNeg (traceForm q q) 1) :
    (expModel n r).HasExponentialDensity
      (signatureBoostStandardHaarMeasure (signatureBoostCrossMeasure (m := p) (k := q))
        ((μPos.map (eK p)).prod (μNeg.map (eK q))))
      (traceForm n r) (((2 : ℝ) ^ (p * q))⁻¹) := by
  let : SecondCountableTopology (U p) := secondCountableTopology_subgroup _
  let : SecondCountableTopology (U q) := secondCountableTopology_subgroup _
  let : LocallyCompactSpace (U p) := (expModel p p).locallyCompactSpace
  let : LocallyCompactSpace (U q) := (expModel q q).locallyCompactSpace
  let : LocallyCompactSpace (K p) := (eK p).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : LocallyCompactSpace (K q) := (eK q).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let ν := signatureBoostCrossMeasure (m := p) (k := q)
  let ηPos := μPos.map (eK p)
  let ηNeg := μNeg.map (eK q)
  let : ηPos.IsHaarMeasure := (eK p).isHaarMeasure_map μPos
  let : ηNeg.IsHaarMeasure := (eK q).isHaarMeasure_map μNeg
  let μ := signatureBoostStandardHaarMeasure ν (ηPos.prod ηNeg)
  let : μ.IsHaarMeasure := isHaarMeasure_signatureBoostStandardHaarMeasure ν (ηPos.prod ηNeg)
  obtain ⟨c, _, hc⟩ := (expModel n r).exists_hasExponentialDensity μ (traceForm n r)
    (nondegenerate_matrixRealTraceForm_signature n r)
  let dPos := Module.finrank ℝ (Lie p p)
  let dNeg := Module.finrank ℝ (Lie q q)
  let bPos := Module.finBasis ℝ (Lie p p)
  let bNeg := Module.finBasis ℝ (Lie q q)
  let aPos := bPos.map (eLie p)
  let aNeg := bNeg.map (eLie q)
  let b₀ := (Complex.basisOneI.matrix (Fin p) (Fin q)).prod (aPos.prod aNeg)
  let I := Q ⊕ (Fin dPos ⊕ Fin dNeg)
  let e := Fintype.equivFin I
  let M := signatureBoostLieCoordinates (n := n) (r := r)
  let b := (b₀.reindex e).map M
  let T := (b₀.reindex e).equivFunL.symm
  let F := signatureBoostExponentialChart ∘ T
  have hd : Fintype.card I = Fintype.card Q + dPos + dNeg := by simp [I]; omega
  have hlin : M ∘ T = b.equivFun.symm := by
    funext x
    change M (T x) = ((b₀.reindex e).map M).equivFun.symm x
    rw [Module.Basis.map_equivFun]
    rfl
  have hF0 : F 0 = 1 := by simp [F, Function.comp_apply]
  have hFs : ContDiff ℝ 1 ((fun g : G => g.val.val) ∘ F) :=
    contDiff_signatureBoostExponentialChart.comp T.contDiff
  have hFd : HasFDerivAt ((fun g : G => g.val.val) ∘ F)
      ((Lie n r).subtypeL.comp b.equivFunL.symm.toContinuousLinearMap) 0 := by
    have h := (T.map_zero.symm ▸ hasFDerivAt_signatureBoostExponentialChart_zero).comp
      0 T.toContinuousLinearMap.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    exact congrArg Subtype.val (congrFun hlin x)
  have hlim := (expModel n r).tendsto_normalizedChartBoxMass_of_hasExponentialDensity
    hc b hF0 hFs hFd
  let vPos := Real.sqrt |(LinearMap.BilinForm.toMatrix bPos (traceForm p p)).det|
  let vNeg := Real.sqrt |(LinearMap.BilinForm.toMatrix bNeg (traceForm q q)).det|
  have hgram :
      Real.sqrt |(LinearMap.BilinForm.toMatrix b (traceForm n r)).det| =
        (2 : ℝ) ^ (p * q) * vPos * vNeg := by
    have hM : LinearMap.BilinForm.toMatrix b (traceForm n r) =
        Matrix.reindex e e (LinearMap.BilinForm.toMatrix (b₀.map M) (traceForm n r)) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, b, Module.Basis.reindex_apply, Matrix.reindex_apply]
    dsimp only [vPos, vNeg]
    rw [hM, Matrix.det_reindex_self, toMatrix_traceForm, toMatrix_traceForm, toMatrix_traceForm]
    exact sqrt_abs_det_signatureBoostLieBasis_trace_gram (n := n) (r := r) aPos aNeg
  rw [hgram] at hlim
  have hprod : Tendsto (normalizedChartBoxMass μ F) (𝓝[>] 0) (𝓝 (vPos * vNeg)) := by
    have hA := IsExpLieAlgebra.HasExponentialDensity.tendsto_basis (expModel p p) hPos bPos
    have hD := IsExpLieAlgebra.HasExponentialDensity.tendsto_basis (expModel q q) hNeg bNeg
    simp only [one_mul] at hA hD
    refine (hA.mul hD).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let Cset := (Complex.basisOneI.matrix (Fin p) (Fin q)).equivFun.symm '' ball 0 ε
    let Aset := unitarySkewExp p '' (aPos.equivFun.symm '' ball 0 ε)
    let Dset := unitarySkewExp q '' (aNeg.equivFun.symm '' ball 0 ε)
    have hbox : F '' ball 0 ε = Ψ '' (Cset ×ˢ (Aset ×ˢ Dset)) := by
      dsimp only [F]
      rw [Set.image_comp, show T '' ball 0 ε = (b₀.reindex e).equivFun.symm '' ball 0 ε
        from rfl, image_reindex_basisBox b₀ e hε]
      dsimp only [b₀]
      rw [basisBox_prod _ _ hε, basisBox_prod _ _ hε]
      change (Ψ ∘ Prod.map id (Prod.map (unitarySkewExp p) (unitarySkewExp q))) ''
        (Cset ×ˢ (_ ×ˢ _)) = _
      rw [Set.image_comp]
      apply congrArg (Set.image (⇑Ψ))
      calc
        _ = (id '' Cset) ×ˢ (Prod.map (unitarySkewExp p) (unitarySkewExp q) '' _) :=
          Set.prod_image_image_eq.symm
        _ = Cset ×ˢ (Aset ×ˢ Dset) := by
          rw [Set.image_id]
          exact congrArg (Cset ×ˢ ·) Set.prod_image_image_eq.symm
    have hmass : μ.real (F '' ball 0 ε) = ν.real Cset * (ηPos.real Aset * ηNeg.real Dset) := by
      dsimp only [μ]
      rw [hbox, measureReal_def, signatureBoostStandardHaarMeasure,
        (Ψ).measurableEmbedding.map_apply, Set.preimage_image_eq _ (Ψ).injective,
        ← measureReal_def, measureReal_prod_prod, measureReal_prod_prod]
    have hν : ν.real Cset = (2 * ε) ^ Fintype.card Q := crossBox_real hε
    rw [normalizedChartBoxMass, hmass, hν, map_real_compactBox, map_real_compactBox, hd,
      pow_add, pow_add]
    dsimp only [dPos, dNeg]
    field_simp
  have hv (m d : ℕ) (b' : Module.Basis (Fin d) ℝ (Lie m m)) :
      0 < Real.sqrt |(LinearMap.BilinForm.toMatrix b' (traceForm m m)).det| :=
    Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b').mp
      (nondegenerate_matrixRealTraceForm_signature m m)))
  have hlimEq := tendsto_nhds_unique hlim hprod
  have hvPos := hv p dPos bPos
  have hvNeg := hv q dNeg bNeg
  have hmul : c * (2 : ℝ) ^ (p * q) = 1 := by
    apply (mul_left_inj' (mul_pos hvPos hvNeg).ne').1
    simpa only [one_mul, mul_assoc] using hlimEq
  rwa [← eq_inv_of_mul_eq_one_left hmul]

end

end Langlands.Shimura
