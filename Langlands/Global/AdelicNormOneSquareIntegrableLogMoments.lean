import Langlands.Global.AdelicLogHeightTranslation
import Langlands.Global.AdelicWeakConstantTermLeviEstimates
import Langlands.Global.AdelicIwasawaWithInfiniteCompact
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.AdelicLogSquareIntegrableCompactTranslation
import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # Weighted norm-one tests from the full-parabolic Schwartz estimate -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RepresentationGrowth
  RestrictionSplitCentre AdelicSiegelFactors

section Heights

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} {N : ℕ}
  (rho : MatrixRepresentation G (Fin N))

/-- The logarithmic height on a rational class is preserved by a group-scheme
isomorphism with the ambient matrix representation pulled back. -/
theorem rationalLogHeight_restrict_iso (e : M ≅ G) (x : AdelicGroupPoints F M) :
    rationalLogHeight F M (rho.restrict e.hom) (LeftCosetSpace.mk (rationalSubgroup F M) x) =
      rationalLogHeight F G rho
        (LeftCosetSpace.mk (rationalSubgroup F G) (map F M G e.hom x)) := by
  let a := map F M G e.hom
  let gM (r : rationalSubgroup F M) := adelicSourceNorm F M (rho.restrict e.hom) (r.val * x)
  let gG (r : rationalSubgroup F G) := adelicSourceNorm F G rho (r.val * a x)
  have ha (q : RationalGroupPoints F M) :
      a (rational F M q) = rational F G (M.affinePointsTarget e.hom (CommAlgCat.of F F) q) :=
    map_rational e.hom q
  have hnorm (y : AdelicGroupPoints F M) :
      adelicSourceNorm F M (rho.restrict e.hom) y = adelicSourceNorm F G rho (a y) := by
    unfold adelicSourceNorm
    rw [adelicMatrix_restrict]
  have hr : range gM = range gG := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨_, ⟨q, rfl⟩⟩, rfl⟩
      let q' := M.affinePointsTarget e.hom (CommAlgCat.of F F) q
      refine ⟨⟨rational F G q', ⟨q', rfl⟩⟩, ?_⟩
      simp only [gM, gG, hnorm, map_mul, ha, q']
    · rintro _ ⟨⟨_, ⟨q, rfl⟩⟩, rfl⟩
      refine ⟨⟨_, ⟨G.affinePointsTarget (inv e.hom) (CommAlgCat.of F F) q, rfl⟩⟩, ?_⟩
      simp only [gM, gG, hnorm, map_mul]
      rw [show a (rational F M (G.affinePointsTarget (inv e.hom) (CommAlgCat.of F F) q)) =
        rational F G q from map_rational_inv_of_isIso (p := e.hom) q]
  rw [Langlands.Global.rationalLogHeight_mk_eq, Langlands.Global.rationalLogHeight_mk_eq]
  exact congrArg (fun s : Set ℝ => 1 + Real.log (max 1 (sInf s))) hr

end Heights

private theorem integrable_prod_of_fibre_norm_constant {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {dX : Measure X} [IsFiniteMeasure dX]
    {dY : Measure Y} [SFinite dY] {f : X × Y → ℝ}
    (hf : AEStronglyMeasurable f (dX.prod dY))
    (hInt : ∀ x, Integrable (fun y => f (x, y)) dY) (A : ℝ)
    (hA : ∀ x, (∫ y, ‖f (x, y)‖ ∂dY) = A) : Integrable f (dX.prod dY) := by
  refine (integrable_prod_iff hf).mpr ⟨Eventually.of_forall hInt, ?_⟩
  exact (integrable_const A).congr (Eventually.of_forall fun x => (hA x).symm)

/-- The full-parabolic specialization of the Levi Schwartz estimate gives every
logarithmic `L²` moment for a square-integrable automorphic test on the norm-one quotient. -/
def NormOneSquareIntegrableLogMomentsStatement : Prop :=
  SquareIntegrableInducedFormLeviSchwartzStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ ψ : AdelicGroupPoints F G → ℂ,
    IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
      (K.comap (ofInfinite F G).toMonoidHom) rho ψ →
    IsLeftInvariantUnder F G (canonicalSubgroup F G) ψ →
    MemLp (normOneRationalRestriction ψ) 2 (normOneRationalQuotientHaarMeasure F G) →
    ∀ n : ℕ, MemLp (fun q => normOneRationalRestriction ψ q *
      ((rationalLogHeight F G rho (normOneQuotientInclusion F G q) : ℝ) : ℂ) ^ n)
      2 (normOneRationalQuotientHaarMeasure F G)

set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem normOneSquareIntegrableLogMoments : NormOneSquareIntegrableLogMomentsStatement := by
  classical
  intro hSch F _ _ G _ _ _ hG K N d rho hsmooth hcalc hMax hρ ψ hψ hCentre hL2 n
  obtain ⟨T, i, ν, T₀, j, hSetup⟩ := siegelAlgebraicSetupExistence.{0} F G hG
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hSetup.1 ν hSetup.2.1
  let J := fam.top
  let : IsClosedImmersion (fam.p fam.bot).hom.hom.left := fam.isClosedImmersion_p fam.bot
  obtain ⟨K₀, hK₀, hInfinite⟩ := iwasawaWithInfiniteCompact F G (fam.P fam.bot) (fam.p fam.bot)
    hG (fam.isCompatible fam.bot).parabolic _ hMax.isMaximalCompact_comap_ofInfinite
  let hMin := hK₀.isIwasawaCompact
  let M := fam.M J
  let levi := fam.l J ≫ fam.p J
  let : IsIso levi := fam.isIso_topLevi
  let e := asIso levi
  let qIso := normOneQuotientIso (F := F) e
  let τ (q : NormOneRationalQuotient F G) := rationalLogHeight F G rho (normOneQuotientInclusion F G q)
  let τM (q : NormOneRationalQuotient F M) := rationalLogHeight F M (rho.restrict levi)
    (normOneQuotientInclusion F M q)
  let dK := compactHaarProbability F G K₀ hMin.isCompact
  let dM := normOneRationalQuotientHaarMeasure F M
  let dG := normOneRationalQuotientHaarMeasure F G
  let : IsFiniteMeasure dM := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M
    (fam.isCompatible J).levi.isConnectedReductive
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure F G K₀ hMin.isCompact
  let _ := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  obtain ⟨c, hc, hcMap⟩ := normOneQuotientIsoHaar (F := F) e
  have hIntegrable (f : NormOneRationalQuotient F G → ℝ) :
      Integrable (f ∘ qIso) dM ↔ Integrable f dG := by
    rw [← integrable_map_equiv qIso f, hcMap,
      integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top]
  have hNorm (q : NormOneRationalQuotient F M) : τM q = τ (qIso q) := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change τM (LeftCosetSpace.mk (rationalNormOneSubgroup F M) x) =
        τ (qIso (LeftCosetSpace.mk (rationalNormOneSubgroup F M) x))
      simp only [τM, τ, qIso, normOneQuotientInclusion_mk]
      exact rationalLogHeight_restrict_iso rho e x.val
  let k₁ (k : K₀) : normOneSubgroup F G := ⟨k.val,
    compactSubgroup_le_normOneSubgroup F G K₀ hMin.isCompact k.property⟩
  let R (k : K₀) := LeftCosetSpace.rightTranslate (rationalNormOneSubgroup F G) (k₁ k)
  have hR (k : K₀) : MeasurePreserving (R k) dG dG :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (k₁ k)
  let v := normOneRationalRestriction ψ
  let f (z : K₀ × NormOneRationalQuotient F M) :=
    ψ (map F M G levi (z.2.out : normOneSubgroup F M).val * z.1.val)
  have hLeviInv (k : K₀) : IsLeftInvariantUnder F M (rationalSubgroup F M)
      (fun x => ψ (map F M G levi x * k.val)) := by
    rintro _ ⟨q, rfl⟩ x
    change ψ (map F M G levi (rational F M q * x) * k.val) = ψ (map F M G levi x * k.val)
    rw [map_mul, mul_assoc]
    exact hψ.1 _ (rationalImage_le_rationalSubgroup levi ⟨q, rfl⟩) _
  have hTranslate (k : K₀) (q : NormOneRationalQuotient F M) :
      f (k, q) = v (R k (qIso q)) := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change normOneRationalRestriction (fun y => ψ (map F M G levi y * k.val))
        (LeftCosetSpace.mk (rationalNormOneSubgroup F M) x) =
          normOneRationalRestriction ψ (LeftCosetSpace.rightTranslate (rationalNormOneSubgroup F G)
            (k₁ k) (normOneQuotientIso e (LeftCosetSpace.mk (rationalNormOneSubgroup F M) x)))
      rw [normOneQuotientIso_mk, LeftCosetSpace.rightTranslate_mk,
        normOneRationalRestriction_mk (hLeviInv k), normOneRationalRestriction_mk hψ.1]
      rfl
  have hfC : Continuous f := by
    refine LeftCosetSpace.continuous_out_of_invariant _
      (fun (k : K₀) (x : normOneSubgroup F M) => ψ (map F M G levi x.val * k.val)) ?_ ?_
    · exact hψ.2.1.1.comp
        (((map F M G levi).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst))
    · rintro k _ ⟨q, rfl⟩ x
      exact hLeviInv k _ ⟨q, rfl⟩ _
  have hψInd : IsSquareIntegrableInducedForm K₀ hMin.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) ψ := by
    have hAuto : IsAutomorphicFunctionOn F G hsmooth hcalc
        (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J))
        (K₀.comap (ofInfinite F G).toMonoidHom) rho ψ := by
      rw [hInfinite, fam.parabolicQuotientSubgroup_top]
      exact hψ
    have hCov : IsSplitComponentEquivariant (fam.p J) (fam.l J) ψ := by
      intro z hz g
      rw [fam.halfModulusParameter_top_eq_zero, InducedInnerProductIntegrable.parameterPower_zero, one_mul,
        ← map_comp_apply_of_hom]
      exact hCentre _ (map_mem_canonicalSubgroup e hz) g
    apply (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hMin.isCompact rho hsmooth hcalc
      hAuto hCov).mpr
    change Integrable (fam.normOneLeviSquare J ψ : K₀ × NormOneRationalQuotient F M → ℝ) (dK.prod dM)
    have hEq : (fam.normOneLeviSquare J ψ : K₀ × NormOneRationalQuotient F M → ℝ) = fun z => ‖f z‖ ^ 2 := by
      funext z
      simp only [StandardParabolicFamily.normOneLeviSquare, f, levi, ← map_comp_apply_of_hom]
      rfl
    rw [hEq]
    let g (q : NormOneRationalQuotient F G) := ‖v q‖ ^ 2
    have hg : Integrable g dG := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    refine integrable_prod_of_fibre_norm_constant (hfC.norm.pow 2).aestronglyMeasurable
      ?_ ((c : ℝ) * ∫ q, g q ∂dG) ?_
    · intro k
      simp only [hTranslate]
      exact (hIntegrable (g ∘ R k)).mpr ((hR k).integrable_comp_of_integrable hg)
    · intro k
      simp only [Real.norm_of_nonneg (sq_nonneg _), hTranslate k]
      change (∫ q, (g ∘ R k) (qIso q) ∂dM) = _
      rw [← integral_map_equiv qIso (g ∘ R k), hcMap, integral_smul_measure]
      have ha := (hR k).integral_comp (LeftCosetSpace.rightTranslateHomeomorph
        (rationalNormOneSubgroup F G) (k₁ k)).toMeasurableEquiv.measurableEmbedding g
      simp only [Function.comp_apply, ENNReal.coe_toReal, smul_eq_mul]
      exact congrArg (fun t : ℝ => (c : ℝ) * t) ha
  have hW := hSch F G hG K₀ rho hsmooth hcalc hK₀.1 hρ fam hMin J ψ hψInd n
  let fW (z : K₀ × NormOneRationalQuotient F M) := f z * ((τM z.2 : ℝ) : ℂ) ^ n
  have hFW : MemLp fW 2 (dK.prod dM) := hW
  obtain ⟨k, hk⟩ := ((memLp_two_iff_integrable_sq_norm hFW.aestronglyMeasurable).mp hFW).prod_right_ae.exists
  let g (q : NormOneRationalQuotient F G) := ‖v (R k q) * ((τ q : ℝ) : ℂ) ^ n‖ ^ 2
  have hg : Integrable g dG := by
    apply (hIntegrable g).mp
    refine hk.congr (Eventually.of_forall fun q => ?_)
    simp only [fW, Function.comp_apply, hTranslate, hNorm, g]
  let rInv := LeftCosetSpace.rightTranslate (rationalNormOneSubgroup F G) (k₁ k)⁻¹
  have hInvComp (q : NormOneRationalQuotient F G) : R k (rInv q) = q := by
    simp only [R, rInv, LeftCosetSpace.rightTranslate_mul, inv_mul_cancel,
      LeftCosetSpace.rightTranslate_one]
  have hgInv : Integrable (g ∘ rInv) dG :=
    (measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (k₁ k)⁻¹).integrable_comp_of_integrable hg
  obtain ⟨B, hB, hHeight⟩ := exists_rationalLogHeight_rightTranslate_le rho (k₁ k).val
  have hBound (q : NormOneRationalQuotient F G) : τ q ≤ B * τ (rInv q) := by
    have hh := hHeight (normOneQuotientInclusion F G (rInv q))
    rw [← normOneQuotientInclusion_rightTranslate] at hh
    change τ (R k (rInv q)) ≤ B * τ (rInv q) at hh
    rwa [hInvComp] at hh
  have hτmeas : Measurable τ := (measurable_rationalLogHeight rho).comp
    (continuous_normOneQuotientInclusion F G).measurable
  have hMeas : AEStronglyMeasurable (fun q => v q * ((τ q : ℝ) : ℂ) ^ n) dG :=
    hL2.aestronglyMeasurable.mul ((Complex.continuous_ofReal.measurable.comp hτmeas).pow_const _).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
  refine (hgInv.const_mul ((B ^ n) ^ 2)).mono'
    ((continuous_id.pow 2).comp_aestronglyMeasurable hMeas.norm) ?_
  filter_upwards with q
  have hτ₀ (z : NormOneRationalQuotient F G) : 0 ≤ τ z := zero_le_one.trans (one_le_rationalLogHeight rho _)
  change ‖‖v q * ((τ q : ℝ) : ℂ) ^ n‖ ^ 2‖ ≤ (B ^ n) ^ 2 * g (rInv q)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [g, hInvComp, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hτ₀ _)]
  calc (‖v q‖ * τ q ^ n) ^ 2 ≤ (‖v q‖ * (B * τ (rInv q)) ^ n) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (hτ₀ _) _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hτ₀ _) (hBound q) n) (norm_nonneg _)) _
    _ = _ := by rw [mul_pow B]; ring

end Langlands.Global
