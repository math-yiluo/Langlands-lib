import Langlands.Representation.RealReductive.UnitarySingleRankOneNormalization
import Langlands.Representation.RealReductive.UnitaryLieMatrixOrbitalIntegral

/-!
# The elliptic orbital integral along the rank-one Cartan line

The traceless diagonal in a singleton product of signature \((1,1)\) gives
the elliptic sheet integral in the discriminant coordinates.
-/

open Function Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.TraceFormula
  MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*}

local notation "A" => ProductMatrices ι 2
local notation "Angles" => TorusAngles ι 2
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "sig" => (fun _ : ι => 1)
local notation "G" => productUnitaryGroup ι 2 sig
local notation "U" => signatureUnitary 2 1

/-- The traceless line in the angular Cartan of a size-two factor. -/
def unitaryRankOneCartanLine : ℝ →ₗ[ℝ] Angles where
  toFun t ik := if ik.2 = 0 then t else -t
  map_add' s t := by
    ext ik
    by_cases h : ik.2 = 0 <;> simp [h, add_comm]
  map_smul' c t := by
    ext ik
    by_cases h : ik.2 = 0 <;> simp [h, mul_neg]

/-- The traceless skew-adjoint realization of the rank-one coordinates. -/
def unitaryRankOneTestMap : (ℝ × ℂ) →ₗ[ℝ] A where
  toFun v _ := Complex.I • rankOneSignatureMatrix 1 v
  map_add' v w := funext fun _ => by rw [Pi.add_apply, map_add, smul_add]
  map_smul' c v := funext fun _ => by
    change Complex.I • rankOneSignatureMatrix 1 (c • v) =
      c • (Complex.I • rankOneSignatureMatrix 1 v)
    rw [map_smul, smul_comm]

variable [Unique ι] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem unitaryRankOneTestMap_injective :
    Injective (unitaryRankOneTestMap (ι := ι)) := by
  intro v w h
  apply rankOneSignatureMatrix_injective 1
  apply (smul_right_injective Mat Complex.I_ne_zero)
  exact congrFun h default

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
theorem unitaryRankOneTestMap_axis (t : ℝ) :
    (unitaryRankOneTestMap (ι := ι)) (t, 0) = torusAngleMap ι 2 (unitaryRankOneCartanLine t) := by
  funext i
  rw [torusAngleMap_apply]
  change Complex.I • rankOneSignatureMatrix 1 (t, 0) =
    Matrix.diagonal (fun k : Fin 2 => ((if k = 0 then t else -t : ℝ) : ℂ) * Complex.I)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rankOneSignatureMatrix, mul_comm]

omit [DecidableEq ι] in
private theorem unitaryLieMatrixConjugation_rankOneTestMap (g : G) (v : ℝ × ℂ) :
    unitaryLieMatrixConjugation g (unitaryRankOneTestMap v) =
      unitaryRankOneTestMap (rankOneAdjointEquiv (unitarySingleFactorEquiv sig g)⁻¹ v) := by
  funext i
  rw [Subsingleton.elim i default]
  let e := unitarySingleFactorEquiv (n := 2) sig
  change (e g⁻¹).val.val * (Complex.I • rankOneSignatureMatrix 1 v) * (e g).val.val =
    Complex.I • rankOneSignatureMatrix 1 (rankOneAdjointEquiv (e g)⁻¹ v)
  rw [rankOneSignatureMatrix_adjointEquiv, map_inv, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private def unitaryRankOneReference : Angles :=
  fun ik => if ik.2 = 0 then 0 else Real.pi

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem unitaryRankOneReference_circlePoint (i : ι) (k : Fin 2) :
    circlePoint (unitaryRankOneReference (i, k)) = if k = 0 then 1 else -1 := by
  fin_cases k <;> norm_num [unitaryRankOneReference, circlePoint, Complex.exp_pi_mul_I]

omit [Unique ι] [DecidableEq ι] in
private theorem vandermonde_unitaryRankOneReference_ne_zero :
    vandermonde ι 2 unitaryRankOneReference ≠ 0 := by
  rw [unitaryVandermonde_ne_zero_iff]
  intro i a b hab
  change circlePoint (unitaryRankOneReference (i, a)) =
    circlePoint (unitaryRankOneReference (i, b)) at hab
  rw [unitaryRankOneReference_circlePoint, unitaryRankOneReference_circlePoint] at hab
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem unitaryMatrices_unitaryRankOneReference (i : ι) :
    unitaryMatrices ι 2 sig (torusPoint ι 2 sig unitaryRankOneReference) i =
      rankOneSignatureMatrix 1 (1, 0) := by
  change Matrix.diagonal (fun k => circlePoint (unitaryRankOneReference (i, k))) =
    rankOneSignatureMatrix 1 (1, 0)
  simp_rw [unitaryRankOneReference_circlePoint]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [rankOneSignatureMatrix, rankOneJHermitian]

private theorem rankOneSignatureMatrix_axis (t : ℝ) :
    rankOneSignatureMatrix 1 (t, 0) = (t : ℂ) • rankOneSignatureMatrix 1 (1, 0) := by
  have h := (rankOneSignatureMatrix 1).map_smul t (1, 0)
  simpa [Complex.real_smul] using h

omit [Unique ι] [DecidableEq ι] in
private theorem hasCompactSupport_unitaryLieRankOneCartanPullback
    {F : A → ℂ} (hS : HasCompactSupport F) {t : ℝ} (ht : t ≠ 0) :
    HasCompactSupport (fun g : G =>
      F (unitaryLieMatrixConjugation g (unitaryRankOneTestMap (t, 0)))) := by
  let d (_ : ι) (k : Fin 2) := ((if k = 0 then t else -t : ℝ) : ℂ) * Complex.I
  have hd (i : ι) : Injective (d i) := by
    intro a b hab
    dsimp [d] at hab
    have h := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hab)
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact ht (by linarith)
    · exact ht (by linarith)
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨K, hK, hnear⟩ := exists_compact_unitaryLieMatrixConjugators (p := sig) d hd R
  refine HasCompactSupport.of_support_subset_isCompact hK fun g hg => ?_
  apply hnear.self_of_nhds g
  have h := hR _ (subset_tsupport _ hg)
  rwa [unitaryRankOneTestMap_axis] at h

omit [Unique ι] [DecidableEq ι] in
private theorem unitaryLieMatrixConjugation_mul_rankOne (a g : G) (X : A) :
    unitaryLieMatrixConjugation g (unitaryLieMatrixConjugation a X) =
      unitaryLieMatrixConjugation (a * g) X := by
  change unitaryMatricesHom g⁻¹ * (unitaryMatricesHom a⁻¹ * X * unitaryMatricesHom a) *
    unitaryMatricesHom g = unitaryMatricesHom (a * g)⁻¹ * X * unitaryMatricesHom (a * g)
  simp only [mul_inv_rev, map_mul, mul_assoc]

/-- The orbital integral on the nonzero traceless Cartan line is the
normalized elliptic sheet integral, multiplied by the trace-normalized
regular centralizer mass. -/
theorem unitaryLieTorusOrbitGroupIntegral_rankOneCartanLine
    (μ : Measure G) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) 1)
    {F : A → ℂ} (hF : Continuous F) (hS : HasCompactSupport F) {t : ℝ} (ht : t ≠ 0) :
    unitaryLieTorusOrbitGroupIntegral μ F (unitaryRankOneCartanLine t) =
      ((2 * Real.pi) ^ 2 : ℝ) • rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t)
        (F ∘ unitaryRankOneTestMap) := by
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let e := unitarySingleFactorEquiv (n := 2) sig
  let v := rankOneEllipticRepresentative t
  obtain ⟨k, hk⟩ := (mem_rankOneOrbit_iff 1 (t, 0) v).mp
    ((rankOneOrbit_ellipticRepresentative ht) ▸ MulAction.mem_orbit_self v)
  let a : G := e.symm k⁻¹
  have ha : e a = k⁻¹ := e.apply_symm_apply _
  let α : Angles := unitaryRankOneReference
  let z := torusPoint ι 2 sig α
  let δ := twistedConj (MonoidHom.id G) a z
  have hα : vandermonde ι 2 α ≠ 0 := vandermonde_unitaryRankOneReference_ne_zero
  obtain ⟨M⟩ := nonempty_orbitMeasures_of_isRegularPoint μ zero_lt_one
    ((isRegularPoint_torusPoint_iff sig α).mpr hα)
  let N := M.conj a
  have hmass : N.centralizer.real univ = (2 * Real.pi) ^ 2 := by
    let E := twistedCentralizerConj (MonoidHom.id G) a z
    have hE : Measurable (E : pointCentralizer ι 2 sig z → pointCentralizer ι 2 sig δ) :=
      E.continuous.measurable
    change ((M.centralizer.map E) univ).toReal = _
    rw [Measure.map_apply hE MeasurableSet.univ, preimage_univ]
    simpa using M.toReal_centralizer_univ_torusPoint ι 2 sig hα
  have hscaled : rankOneSignatureMatrix 1 v = (t : ℂ) • unitaryMatrices ι 2 sig δ default := by
    rw [← hk, rankOneSignatureMatrix_adjointEquiv, rankOneSignatureMatrix_axis,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    change k.val.val * _ * (k.val⁻¹).val =
      (e a⁻¹).val.val * (unitaryMatrices ι 2 sig z default) * (e a).val.val
    rw [map_inv, ha, inv_inv, unitaryMatrices_unitaryRankOneReference]
    rfl
  have hδ (X : Mat) : Commute X (unitaryMatrices ι 2 sig δ default) ↔
      Commute X (rankOneSignatureMatrix 1 v) := by
    rw [hscaled]
    refine ⟨fun h => h.smul_right _, fun h => ?_⟩
    simpa only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_smul] using
      h.smul_right ((t : ℂ)⁻¹)
  have hc : IsClosed (rankOneOrbit 1 v) := by
    rw [rankOneOrbit_ellipticRepresentative ht, rankOneOrbit_elliptic ht]
    exact (isClosed_eq (continuous_rankOneQuadraticForm _) continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.div_const t))
  let f := F ∘ unitaryRankOneTestMap
  have hf : Continuous f := hF.comp unitaryRankOneTestMap.continuous_of_finiteDimensional
  let Ψ (g : U) := f (rankOneAdjointEquiv g⁻¹ v)
  let Φ (g : G) := F (unitaryLieMatrixConjugation g (unitaryRankOneTestMap (t, 0)))
  have hΦ : HasCompactSupport Φ := hasCompactSupport_unitaryLieRankOneCartanPullback hS ht
  have hv : unitaryLieMatrixConjugation a (unitaryRankOneTestMap (t, 0)) = unitaryRankOneTestMap v := by
    rw [unitaryLieMatrixConjugation_rankOneTestMap, ha, inv_inv, hk]
  have hΨ (g : G) : Ψ (e g) = Φ (a * g) := by
    change f (rankOneAdjointEquiv (e g)⁻¹ v) =
      F (unitaryLieMatrixConjugation (a * g) (unitaryRankOneTestMap (t, 0)))
    rw [← unitaryLieMatrixConjugation_mul_rankOne, hv, unitaryLieMatrixConjugation_rankOneTestMap]
    rfl
  have hΨc : HasCompactSupport Ψ := by
    let b := e.toHomeomorph.symm.trans (Homeomorph.mulLeft a)
    have h : Ψ = Φ ∘ b := by
      funext g
      change Ψ g = Φ (a * e.symm g)
      have hh := hΨ (e.symm g)
      rwa [e.apply_symm_apply] at hh
    rw [h]
    exact hΦ.comp_isClosedEmbedding b.isClosedEmbedding
  have hs : rankOneQuadraticForm (rankOneSignatureSign 1) v ≠ 0 := by
    change rankOneQuadraticForm (-1) (rankOneEllipticRepresentative t) ≠ 0
    rw [rankOneQuadraticForm_ellipticRepresentative]
    exact pow_ne_zero _ ht
  have hI := integral_rankOneAdjointEquiv_eq_normalized_of_singleFactor μ hμ N
    (x := t * Real.sqrt 2) (ρ := |t|) (abs_pos.mpr ht) hs hδ hc hf hΨc
  change (∫ g, Ψ g ∂μ.map e) = N.centralizer.real univ • rankOneNormalizedOrbitIntegral 1 v f at hI
  rw [hmass, ← show (e.toHomeomorph.toMeasurableEquiv : G → U) = e from rfl,
    integral_map_equiv] at hI
  change (∫ g : G, Ψ (e g) ∂μ) = _ at hI
  simp_rw [hΨ] at hI
  rw [integral_mul_left_eq_self Φ a] at hI
  rwa [← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap, ← unitaryRankOneTestMap_axis]

end

end Langlands.RealReductive
