import Langlands.Global.AdelicIrreducibleSubrepresentationFormReduction
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicProperEisensteinPairingRegularity
import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicStandardTopAutomorphy

/-! # Full-group square-integrability and norm-one Siegel decay -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  PositiveRealTorus RepresentationGrowth

section TopPresentation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}

private theorem normOneLeviSquare_top_mk (f : AdelicGroupPoints F G → ℂ)
    (hf : IsLeftInvariantUnder F G (rationalSubgroup F G) f) (k : K)
    (m : normOneSubgroup F (fam.M fam.top)) :
    fam.normOneLeviSquare fam.top f (k, LeftCosetSpace.mk (rationalNormOneSubgroup F _) m) =
      ‖f (map F (fam.M fam.top) G (fam.l fam.top ≫ fam.p fam.top) m.val * k.val)‖ ^ 2 := by
  let l := map F (fam.M fam.top) G (fam.l fam.top ≫ fam.p fam.top)
  let u (x : normOneSubgroup F (fam.M fam.top)) := ‖f (l x.val * k.val)‖ ^ 2
  have hInv : ∀ r ∈ rationalNormOneSubgroup F (fam.M fam.top), ∀ x, u (r * x) = u x := by
    rintro r ⟨q, hq⟩ x
    have hr : l r.val = rational F G ((fam.M fam.top).affinePointsTarget (fam.l fam.top ≫ fam.p fam.top)
        (CommAlgCat.of F F) q) := by
      rw [← congrArg Subtype.val hq]
      exact map_rational _ _
    dsimp only [u, Subgroup.coe_mul]
    rw [map_mul, mul_assoc, hf _ ⟨_, hr.symm⟩]
  change ‖f (map F (fam.P fam.top) G (fam.p fam.top)
    (map F (fam.M fam.top) (fam.P fam.top) (fam.l fam.top)
      (LeftCosetSpace.mk (rationalNormOneSubgroup F _) m).out.val) * k.val)‖ ^ 2 = u m
  rw [← map_comp_apply_of_hom]
  exact LeftCosetSpace.out_mk_of_invariant _ u hInv _

set_option maxHeartbeats 2600000 in
/-- Being square integrable for the full parabolic is independent of the chosen standard family.
The two full Levi presentations are canonically isomorphic over the ambient group. -/
theorem squareIntegrableInducedForm_top_changeFamily (fam' : StandardParabolicFamily F G)
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) {f : AdelicGroupPoints F G → ℂ}
    (hf : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p fam.top) (fam.iU fam.top)
      (fam.l fam.top) f) :
    IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam'.p fam'.top) (fam'.iU fam'.top)
      (fam'.l fam'.top) f := by
  let L := fam.l fam.top ≫ fam.p fam.top
  let L' := fam'.l fam'.top ≫ fam'.p fam'.top
  let : IsIso L := fam.isIso_topLevi
  let : IsIso L' := fam'.isIso_topLevi
  let : IsIso (fam'.p fam'.top) := fam'.isIso_topParabolic
  have hRat : IsLeftInvariantUnder F G (rationalSubgroup F G) f := by
    rw [← fam.parabolicQuotientSubgroup_top]
    exact hf.1.1
  let e := (asIso L').trans (asIso L).symm
  have he : e.hom ≫ L = L' := by simp [e]
  have hAut : IsAutomorphicFunctionOn F G hsmooth hcalc
      (parabolicQuotientSubgroup F (fam'.p fam'.top) (fam'.iU fam'.top) (fam'.l fam'.top))
      (K.comap (ofInfinite F G).toMonoidHom) rho f := by
    rw [fam'.parabolicQuotientSubgroup_top]
    exact ⟨hRat, hf.1.2⟩
  have hCentre : IsLeftInvariantUnder F G (RestrictionSplitCentre.canonicalSubgroup F G) f := by
    intro z hz x
    let m := map F G (fam.M fam.top) (asIso L).inv z
    have hm := RestrictionSplitCentre.map_mem_canonicalSubgroup (asIso L).symm hz
    have hz' : map F (fam.M fam.top) G L m = z := by
      have hId : (asIso L).inv ≫ L = 𝟙 G := (asIso L).inv_hom_id
      dsimp only [m]
      rw [← map_comp_apply_of_hom, hId]
      change z ≫ 𝟙 G.X = z
      exact Category.comp_id _
    have h := hf.2.1 m hm x
    rw [← map_comp_apply_of_hom, ← show L = fam.l fam.top ≫ fam.p fam.top from rfl,
      hz', fam.halfModulusParameter_top_eq_zero, InducedInnerProductIntegrable.parameterPower_zero, one_mul] at h
    exact h
  have hCov := isSplitComponentEquivariant_of_isIso (p := fam'.p fam'.top) fam'.connectedReductive
    (fam'.isCompatible fam'.top).levi hCentre
  apply (fam'.isSquareIntegrableInducedForm_iff_normOneLeviSquare fam'.top hKc rho hsmooth hcalc hAut hCov).mpr
  have hInt := (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare fam.top hKc
    rho hsmooth hcalc hf.1 hf.2.1).mp hf
  let κ := compactHaarProbability F G K hKc
  let m := normOneRationalQuotientHaarMeasure F (fam.M fam.top)
  let m' := normOneRationalQuotientHaarMeasure F (fam'.M fam'.top)
  obtain ⟨c, _, hc⟩ := normOneQuotientIsoHaar e
  let E := (MeasurableEquiv.refl K).prodCongr (normOneQuotientIso e)
  have hE : MeasurePreserving E (κ.prod m') ((c : ℝ≥0∞) • κ.prod m) := by
    refine ⟨E.measurable, ?_⟩
    change (κ.prod m').map (Prod.map id (normOneQuotientIso e)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (normOneQuotientIso e).measurable,
      Measure.map_id, hc, Measure.prod_smul_right]
  have hEq : fam'.normOneLeviSquare fam'.top f = fam.normOneLeviSquare fam.top f ∘ E := by
    funext x
    obtain ⟨k, q⟩ := x
    obtain ⟨w, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    change fam'.normOneLeviSquare fam'.top f (k, LeftCosetSpace.mk _ w) =
      fam.normOneLeviSquare fam.top f (k, normOneQuotientIso e (LeftCosetSpace.mk _ w))
    rw [normOneQuotientIso_mk, normOneLeviSquare_top_mk fam' _ hRat,
      normOneLeviSquare_top_mk fam _ hRat]
    change ‖f (map F (fam'.M fam'.top) G L' w.val * k.val)‖ ^ 2 =
      ‖f (map F (fam.M fam.top) G L (map F (fam'.M fam'.top) (fam.M fam.top) e.hom w.val) * k.val)‖ ^ 2
    rw [← map_comp_apply_of_hom, he]
  rw [hEq]
  exact (hE.integrable_comp_emb E.measurableEmbedding).mpr hInt.smul_measure_nnreal

end TopPresentation

/-- The full-group case of the rapid logarithmic bound in ambient chamber coordinates. -/
def TopSquareIntegrableChamberDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
    ∀ ψ : AdelicGroupPoints F G → ℂ,
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
        (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) ψ →
      ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
        IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
        fam.HasSiegelLogDecayAlongLevi j rho fam.top ψ

/-- Transport the full-group test to the standard family of the given Siegel data and
convert the ambient chamber bound into decay at all norm-one Siegel points. -/
def TopSquareIntegrableNormOneDecayReductionStatement : Prop :=
  TopSquareIntegrableChamberDecayStatement → TopSquareIntegrableNormOneSiegelDecayStatement

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 70000 in
theorem topSquareIntegrableNormOneDecayReduction : TopSquareIntegrableNormOneDecayReductionStatement := by
  intro hDecay F _ _ G _ _ _ fam K hK N d rho hsmooth hcalc hMax hN hrho ψ hψ
    T i ν T₀ j hsetup C t Ω hΩ n
  let hG := fam.connectedReductive
  let std := StandardParabolicFamily.ofMaximalSplitTorus hG i hsetup.1 ν hsetup.2.1
  have hR : SubgroupFunctor.range (fam.p fam.bot) = SubgroupFunctor.range (Standard.parabolicHom fam.i fam.ν ∅) := by
    rw [(fam.isCompatible fam.bot).parabolic_eq, (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2]
    rfl
  have hp₀ : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K := hK.of_range_eq hR
  have hmin := Standard.isMinimalParabolicSubgroup_parabolicHom_of_genericMinimal fam.i fam.ν
    genericMinimalParabolic hG fam.maximalSplit fam.generic
  let : IsClosedImmersion (Standard.parabolicHom fam.i fam.ν ∅).hom.hom.left :=
    Standard.isClosedSubgroup_parabolicHom fam.i fam.ν ∅
  let : IsAffineHom (Standard.parabolicScheme fam.i fam.ν ∅).X.hom :=
    (Standard.isClosedSubgroup_parabolicHom fam.i fam.ν ∅).isAffineHom
  let : IsAffine (Standard.parabolicScheme fam.i fam.ν ∅).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicScheme fam.i fam.ν ∅).X.hom
  have hK' : IsIwasawaCompact (std.p std.bot) K :=
    ChamberDecay.isIwasawaCompact_standardMinimal hG hsetup
      ⟨Standard.parabolicScheme fam.i fam.ν ∅, inferInstance,
        Standard.parabolicHom fam.i fam.ν ∅, inferInstance, hmin, hp₀⟩
  have hψ' := squareIntegrableInducedForm_top_changeFamily fam std hK.isCompact rho hsmooth hcalc hψ
  have hD := hDecay F G std K hK' rho hsmooth hcalc hMax hN hrho ψ hψ' T₀ j hsetup
  obtain ⟨W, hW, hFact⟩ := exists_isCompact_siegelPoint_eq_mul hG hsetup rho hrho C t hΩ
  obtain ⟨D, hD0, hD₀⟩ := exists_adelicLogHeight_mul_le rho hrho hW
  obtain ⟨B, hB, hB₀⟩ := hD t W hW 0 le_rfl n
  refine ⟨B * D ^ n, mul_nonneg hB (pow_nonneg (zero_le_one.trans hD0) _), fun a x hx hxOne => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hFact a x hx hxOne
  have ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν t := by
    obtain ⟨_, _, _, _, _, _, ha, _⟩ := hx
    exact ha
  have hRoot : ∀ β ∈ simpleRelativeRoots std.i std.ν \ std.top.val,
      characterLog F T₀.toGrp a.val (j ≫ β) ≤ 0 := fun _ hb => (hb.2 hb.1).elim
  have hBound := hB₀ a ha hRoot w hw
  let A₀ := positiveMap F G T i T₀ j a
  let Y := 1 + Real.log (adelicHeight F G rho A₀)
  have hY : adelicLogHeight F G rho A₀ ≤ Y := by
    unfold adelicLogHeight Y
    apply add_le_add_right
    apply Real.log_le_log (lt_max_of_lt_left zero_lt_one)
    apply max_le (one_le_adelicHeight F G rho hN A₀)
    rw [adelicHeight_eq_scalar_mul_sourceNorm]
    exact le_mul_of_one_le_left (adelicSourceNorm_pos F G rho hN A₀).le
      (one_le_pow₀ (by exact_mod_cast hN))
  have hσ : adelicLogHeight F G rho (A₀ * w) ≤ D * Y :=
    (hD₀ A₀ w hw).trans (mul_le_mul_of_nonneg_left hY (zero_le_one.trans hD0))
  calc ‖ψ (A₀ * w)‖ * adelicLogHeight F G rho (A₀ * w) ^ n
      ≤ ‖ψ (A₀ * w)‖ * (D * Y) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_adelicLogHeight rho _)) hσ _) (norm_nonneg _)
    _ = (‖ψ (A₀ * w)‖ * Y ^ n) * D ^ n := by rw [mul_pow]; ring
    _ ≤ (B * Real.sqrt (siegelModulus F G T i ν T₀ j a)) * D ^ n :=
      mul_le_mul_of_nonneg_right hBound (pow_nonneg (zero_le_one.trans hD0) _)
    _ = B * D ^ n * Real.sqrt (siegelModulus F G T i ν T₀ j a) := by ring

end Langlands.Global
