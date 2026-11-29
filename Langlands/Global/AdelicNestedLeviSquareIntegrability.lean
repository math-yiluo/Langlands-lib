import Langlands.Global.AdelicNestedLeviNormalizedAutomorphy
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Square integrability of normalized inducing restrictions inside a Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

/-- For a measurable integrable function on a product with a group, averaging
left translates over a finite measured parameter space preserves product
integrability for almost every point of the group. -/
theorem ae_integrable_leftTranslateProduct {H K Y : Type*} [Group K]
    [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace Y] [MeasurableMul₂ K]
    (μH : Measure H) [IsFiniteMeasure μH] (μK : Measure K) [SFinite μK]
    [μK.IsMulLeftInvariant] (ν : Measure Y) [SFinite ν]
    (a : H → K) (ha : Measurable a) (f : K × Y → ℝ) (hf : Measurable f)
    (hInt : Integrable f (μK.prod ν)) :
    ∀ᵐ k ∂μK, Integrable (fun z : H × Y => f (a z.1 * k, z.2)) (μH.prod ν) := by
  let F (z : H × (K × Y)) := f (a z.1 * z.2.1, z.2.2)
  have hF : Measurable F := hf.comp (((ha.comp measurable_fst).mul
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hT (h : H) : MeasurePreserving (fun z : K × Y => (a h * z.1, z.2))
      (μK.prod ν) (μK.prod ν) :=
    (measurePreserving_mul_left μK (a h)).prod (MeasurePreserving.id ν)
  have hProd : Integrable F (μH.prod (μK.prod ν)) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun h => (hT h).integrable_comp_of_integrable hInt, ?_⟩
    refine (integrable_const (∫ z, ‖f z‖ ∂(μK.prod ν))).congr (Eventually.of_forall fun h => ?_)
    have hm : AEStronglyMeasurable (fun z => ‖f z‖)
        ((μK.prod ν).map (fun z : K × Y => (a h * z.1, z.2))) := by
      rw [(hT h).map_eq]
      exact hInt.norm.aestronglyMeasurable
    change ∫ z, ‖f z‖ ∂(μK.prod ν) = ∫ z : K × Y, ‖f (a h * z.1, z.2)‖ ∂(μK.prod ν)
    rw [← integral_map (hT h).measurable.aemeasurable hm, (hT h).map_eq]
  have hSwap : MeasurePreserving (fun z : K × (H × Y) => (z.2.1, (z.1, z.2.2)))
      (μK.prod (μH.prod ν)) (μH.prod (μK.prod ν)) :=
    (measurePreserving_prodAssoc μH μK ν).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
        ((measurePreserving_prodAssoc μK μH ν).symm MeasurableEquiv.prodAssoc))
  exact (hSwap.integrable_comp_of_integrable hProd).prod_right_ae

end Langlands.Analysis

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open InducedInnerProductIntegrable (parameterPower_mul parameterPower_add parameterPower_zero
  parameterPower_of_characterLog_eq_zero)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J) (j : t.P ⟶ fam.P L) (l : fam.M L ⟶ t.P)
  {U : GroupScheme (Spec (CommRingCat.of F))} (iU : U ⟶ t.P)

local notation "GA" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "MA" => AdelicGroupPoints F M
local notation "P" => fam.P L
local notation "Q" => fam.P J
local notation "δ" => halfModulusParameter F Q
local notation "leviMap" => map F M G (fam.l J ≫ fam.p J)
local notation "lA" => map F M Q (fam.l J)
local notation "X" => RestrictionSplitCentre.CanonicalQuotient F (fam.M L)
local notation "dX" => RestrictionSplitCentre.canonicalMeasure F (fam.M L)

private instance innerClosed : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
private instance innerAffine : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
private instance innerFinite : LocallyOfFiniteType t.P.X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (j := t.p) t.parabolic.isClosedSubgroup

private theorem parameterPower_cancel {H : GroupScheme (Spec (CommRingCat.of F))}
    (lam : ComplexCharacterParameter F H) (x : AdelicGroupPoints F H) :
    parameterPower F H lam x * parameterPower F H (-lam) x = 1 := by
  rw [← parameterPower_add, add_neg_cancel, parameterPower_zero]

set_option maxHeartbeats 900000 in
/-- The two successive half-modulus normalizations equal the ambient normalization
on the common Levi, with the inner compact translate absorbed into the ambient argument. -/
theorem normalizedLeviValue_inner_eq (C : Subgroup MA) (hC : IsCompact (C : Set MA))
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) (hl : l ≫ j = fam.l L)
    (φ : GA → ℂ) (k : GA) (m : AdelicGroupPoints F (fam.M L)) (h : C) :
    normalizedLeviValue t.p l (fam.normalizedLeviFibre J φ k) m h.val =
      normalizedLeviValue (fam.p L) (fam.l L) φ m (leviMap h.val * k) := by
  let x := map F (fam.M L) t.P l m
  let y := map F t.P M t.p x
  let z := map F (fam.M L) P (fam.l L) m
  have hxyz : map F t.P P j x = z := by
    dsimp only [x, z]
    rw [← map_comp_apply_of_hom, hl]
  have hMap : leviMap y = map F P G (fam.p L) z := by
    dsimp only [y]
    rw [← map_comp_apply_of_hom t.p, ← hj, map_comp_apply_of_hom j, hxyz]
  have hOuter : map F t.P Q (t.p ≫ fam.l J) x = lA y := map_comp_apply_of_hom t.p x
  have hδ := t.nestedLeviHalfModulus j hj x
  rw [hxyz, hOuter] at hδ
  have hInv : parameterPower F t.P (-halfModulusParameter F t.P) x *
      parameterPower F Q (-δ) (lA y) = parameterPower F P (-halfModulusParameter F P) z := by
    apply mul_left_cancel₀ (show parameterPower F P (halfModulusParameter F P) z ≠ 0 from Complex.exp_ne_zero _)
    rw [parameterPower_cancel, hδ, mul_mul_mul_comm, parameterPower_cancel, parameterPower_cancel, mul_one]
  have hχ : parameterPower F Q (-δ) (lA h.val) = 1 := by
    apply parameterPower_of_characterLog_eq_zero
    rw [characterLog_map, characterLog_eq_zero_on_compactSubgroup F M C hC h.property, map_zero]
  change parameterPower F t.P (-halfModulusParameter F t.P) x *
      fam.normalizedLeviFibre J φ k (y * h.val) =
    parameterPower F P (-halfModulusParameter F P) z * φ (map F P G (fam.p L) z * (leviMap h.val * k))
  unfold normalizedLeviFibre leviFibre
  rw [map_mul (leviMap), mul_assoc, hMap, map_mul (lA), parameterPower_mul, hχ, mul_one, ← hInv]
  ring

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom)
  (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)
  (hcG : AdelicDifferentialCommutator F G hsG)
  (hcM : AdelicDifferentialCommutator F (fam.M J) hsM)

local notation "KM" => K.comap (leviMap).toMonoidHom
local notation "dK" => compactHaarProbability F G K hKc
local notation "ρM" => (fam.l J ≫ fam.p J) ≫ rho
local notation "A₂" => IsSquareIntegrableInducedForm K hKc rho hsG hcG (fam.p L) (fam.iU L) (fam.l L)

/-- Normalized restrictions of square-integrable inducing vectors give
square-integrable inducing vectors for the parabolic inside the outer Levi
at almost every right compact translate. -/
def NestedLeviSquareIntegrabilityStatement : Prop :=
  L ≤ J → j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J → l ≫ j = fam.l L →
    LeviSubgroup.IsGeometricUnipotentRadical iU →
    SubgroupFunctor.range (iU ≫ t.p ≫ fam.l J ≫ fam.p J) ≤
      SubgroupFunctor.range (fam.iU L ≫ fam.p L) →
    0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
    ∀ hMax : IsMaximalCompactSubgroup F M KM,
    ∀ φ : GA → ℂ, A₂ φ →
      ∀ᵐ k : K ∂dK, IsSquareIntegrableInducedForm KM hMax.1 ρM hsM hcM t.p iU l
        (fam.normalizedLeviFibre J φ k.val)

set_option maxHeartbeats 1800000 in
theorem nestedLeviSquareIntegrability :
    t.NestedLeviSquareIntegrabilityStatement j l iU hKc rho hsG hsM hcG hcM := by
  intro hLJ hj hl hu hRange hN hρ hMax hMaxM φ hφ
  let hRed := (fam.isCompatible L).levi.isConnectedReductive
  let : BorelSpace X := RestrictionSplitCentre.canonicalQuotient_borelSpace F (fam.M L)
    centralSplitTorusCharacter hRed
  let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F (fam.M L)) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F
      (fam.M L) hRed
  let : IsFiniteMeasure dX := by
    rw [← (RestrictionSplitCentre.measurePreserving_canonicalNormOneQuotientHomeomorph F (fam.M L)
      hRed).map_eq]
    infer_instance
  let dKM := compactHaarProbability F M KM hMaxM.1
  let c (h : KM) : K := ⟨leviMap h.val, h.property⟩
  have hc : Continuous c := ((leviMap).continuous.comp continuous_subtype_val).subtype_mk _
  let v (k : K) (m : AdelicGroupPoints F (fam.M L)) :=
    normalizedLeviValue (fam.p L) (fam.l L) φ m k.val
  have hφc : Continuous φ := hφ.1.2.1.1
  have hNormCont : Continuous (fun z : AdelicGroupPoints F (fam.M L) × GA =>
      normalizedLeviValue (fam.p L) (fam.l L) φ z.1 z.2) :=
    continuous_normalizedLeviValue (fam.p L) (fam.l L) (φ := φ) hφc
  have hv : Continuous fun w : K × AdelicGroupPoints F (fam.M L) => v w.1 w.2 := by
    let a (w : K × AdelicGroupPoints F (fam.M L)) : AdelicGroupPoints F (fam.M L) × GA :=
      (w.2, w.1.val)
    have hArg : Continuous a :=
      continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    have hComp := hNormCont.comp hArg
    exact hComp
  have hvQ : Continuous fun w : K × X => v w.1 w.2.out :=
    LeftCosetSpace.continuous_out_of_invariant _ v hv fun k =>
      normalizedLeviValue_invariant (fam.p L) (fam.l L) (iU := fam.iU L) (φ := φ) hφ.1.1 hφ.2.1 k.val
  let f (w : K × X) := ‖v w.1 w.2.out‖ ^ 2
  have hInt : Integrable f ((dK).prod dX) := by
    simpa only [f, v, sq_norm_normalizedLeviValue] using hφ.2.2
  have hF := Analysis.ae_integrable_leftTranslateProduct dKM dK dX c hc.measurable f
    (hvQ.norm.pow 2).measurable hInt
  filter_upwards [hF] with k hk
  refine ⟨t.nestedLeviNormalizedAutomorphy j l iU rho hsG hsM hcG hcM
      hLJ hj hl hu hRange hN hρ hMax hMaxM φ hφ.1 k,
    t.normalizedLeviFibre_nestedCovariance j l hj hl hφ.2.1 k.val, ?_⟩
  refine hk.congr (Eventually.of_forall fun w => ?_)
  change ‖normalizedLeviValue (fam.p L) (fam.l L) φ w.2.out (leviMap w.1.val * k.val)‖ ^ 2 = _
  rw [← t.normalizedLeviValue_inner_eq j l KM hMaxM.1 hj hl φ k.val w.2.out w.1,
    sq_norm_normalizedLeviValue]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
