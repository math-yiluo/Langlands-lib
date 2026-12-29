import Langlands.Global.AdelicParabolicQuotientSplitIntegral
import Langlands.Global.AdelicSpectralIntegralLeviTest

/-! # Pairing a parabolic section against an ambient function in split coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus AdelicSubgroupPoints

section Abstract

variable {N B M K : Type*} [MeasurableSpace N] [MeasurableSpace B] [MeasurableSpace M]
  [MeasurableSpace K]

/-- Integrate out the radical first, retaining integrability of the average. -/
theorem integral_shell_eq_integral_average (dn : Measure N) (db : Measure B) (dm : Measure M)
    (dk : Measure K) [SFinite dn] [SFinite db] [SFinite dm] [SFinite dk]
    {Φ : (N × (B × M)) × K → ℂ} (hΦ : Integrable Φ ((dn.prod (db.prod dm)).prod dk))
    (g : B → M × K → ℂ) (hg : ∀ b m k, (∫ n, Φ ((n, (b, m)), k) ∂dn) = g b (m, k)) :
    Integrable (fun w : B × (M × K) => g w.1 w.2) (db.prod (dm.prod dk)) ∧
      ∫ z, Φ z ∂((dn.prod (db.prod dm)).prod dk) = ∫ b, ∫ y, g b y ∂(dm.prod dk) ∂db := by
  let e : (N × (B × M)) × K ≃ᵐ N × (B × (M × K)) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl N) MeasurableEquiv.prodAssoc)
  have he : MeasurePreserving e ((dn.prod (db.prod dm)).prod dk)
      (dn.prod (db.prod (dm.prod dk))) := by
    have h1 := measurePreserving_prodAssoc dn (db.prod dm) dk
    have h2 := (MeasurePreserving.id dn).prod (measurePreserving_prodAssoc db dm dk)
    exact h2.comp h1
  let Ψ := Φ ∘ e.symm
  have hΨ : Ψ ∘ e = Φ := by funext z; simp only [Ψ, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hint : Integrable Ψ (dn.prod (db.prod (dm.prod dk))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (hΨ ▸ hΦ)
  have havg (w : B × (M × K)) : (∫ n, Ψ (n, w) ∂dn) = g w.1 w.2 := hg w.1 w.2.1 w.2.2
  have hG := hint.integral_prod_right.congr (Filter.Eventually.of_forall havg)
  refine ⟨hG, ?_⟩
  rw [← hΨ, Function.comp_def, he.integral_comp' Ψ, integral_prod_symm _ hint]
  exact (integral_congr_ae (Filter.Eventually.of_forall havg)).trans (integral_prod _ hG)

end Abstract

open Automorphic.GroupSchemeFunctions
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "Pts" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible J).levi.isConnectedReductive
local notation "rad" => SubgroupFunctor.range (u ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "mG" => map F M G (l ≫ p)
local notation "eB" => fam.relativeSplitCoordinatesEquiv J
local notation "fdN" => LeftCosetSpace.fundamentalDomain ΓN
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G rad)
local notation "fdM" => LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M)
  (isDiscrete_rationalNormOneSubgroup F M)

private local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
private local instance : IsAffineHom (fam.M J).X.hom := (hM).isAffineHom
private local instance : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
      ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
    (fam.isUnipotentRadical J)
private local instance : IsClosedImmersion (u ≫ p).hom.hom.left := fam.closedU J
local instance pairedRadicalPointsClosed : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (u ≫ p)
private local instance : LocallyCompactSpace N := (pairedRadicalPointsClosed fam J).locallyCompactSpace
private local instance : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
  fam.compactSpace_radicalRationalQuotient J


/-- Pair the radical-invariant section with the constant term of the test function. -/
def averagedSectionPairing (f : Pts → ℂ) (φ : ContinuousRationalFunctions F G) (z : Pts) : ℂ :=
  f z * conj (fam.constantTerm J (evaluate F G φ) z)

local notation "dP" => LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "dY" => fam.leviCompactMeasure J hK
local notation "X" => (fam.relativeSimpleRoots J → ℝ)

/-- A single normalization works for every section and continuous rational-invariant
function for which the product is integrable on the parabolic quotient. -/
theorem exists_integral_parabolicQuotient_pairing_eq_split :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (f : Pts → ℂ) (φ : ContinuousRationalFunctions F G), Measurable f →
        (∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) →
        (∀ (n : N) (x : Pts), f (n.val * x) = f x) →
        let H := fun q : LeftCosetSpace Γ => f q.out.val * conj (evaluate F G φ q.out.val)
        let L := fun (x : X) (y : M₁ × K) => fam.averagedSectionPairing J f φ (fam.relativeSplitPoint J ((eB).symm x) * (mG y.1.val * y.2.val))
        Integrable H dP →
        (∀ᵐ x ∂(volume : Measure X), Integrable (L x) dY) ∧
        Integrable (fun x : X => (fam.relativeSplitCoordinateDensity J x).toReal • ∫ y, L x y ∂dY) ∧
        (∫ q, H q ∂dP) = (c : ℝ) * ∫ x, (fam.relativeSplitCoordinateDensity J x).toReal *
          ∫ y, L x y ∂dY := by
  obtain ⟨da, hda, hsf, ⟨c, hc, hchart⟩, hshell⟩ :=
    fam.integral_parabolicQuotient_eq_shellCoordinates J hK
  refine ⟨c, hc, fun f φ hf hinv hN => ?_⟩
  intro H L hint
  have : SigmaFinite da := hsf
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (rationalNormOneSubgroup F M)
      (isDiscrete_rationalNormOneSubgroup F M)) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M hM
  have : IsFiniteMeasure ((Measure.haar : Measure M₁).restrict fdM) :=
    isFiniteMeasure_restrict.mpr (LeftCosetSpace.haar_fundamentalDomain_ne_top _ _)
  let f₁ : normOneSubgroup F G → ℂ := fun x => f x.val * conj (evaluate F G φ x.val)
  have hf₁ : Measurable f₁ := (hf.comp measurable_subtype_coe).mul
    (Complex.continuous_conj.measurable.comp (φ.property.measurable.comp measurable_subtype_coe))
  have hinv₁ (r : parabolicRationalNormOneSubgroup p) (x : normOneSubgroup F G) :
      f₁ ((r : normOneSubgroup F G) * x) = f₁ x := by
    obtain ⟨_, ⟨t, rfl⟩, heq⟩ := r.property
    rw [← heq]
    change f (map F (fam.P J) G p (rational F (fam.P J) t) * x.val) * conj
      (evaluate F G φ (map F (fam.P J) G p (rational F (fam.P J) t) * x.val)) = _
    have ht : map F (fam.P J) G p (rational F (fam.P J) t) ∈ rationalImage F p := ⟨t, rfl⟩
    rw [hinv _ ht, map_rational, evaluate_rational_mul F G]
  obtain ⟨hI, hE⟩ := hshell f₁ hf₁ hinv₁ hint
  let g : B → M₁ × K → ℂ := fun b y =>
    fam.averagedSectionPairing J f φ (fam.relativeSplitPoint J b * (mG y.1.val * y.2.val))
  have hgz (b : B) (m : M₁) (k : K) :
      (∫ n in fdN, f₁ (fam.shellGroupCoordinates J hK ((n, (b, m)), k)) ∂dn) = g b (m,k) := by
    let x := fam.relativeSplitPoint J b * (mG m.val * k.val)
    have hval (n : N) : f₁ (fam.shellGroupCoordinates J hK ((n, (b, m)), k)) =
        f x * conj (evaluate F G φ (n.val * x)) := by
      unfold f₁
      rw [show (fam.shellGroupCoordinates J hK ((n, (b, m)), k)).val = n.val * x by
        change (normOneRelativeParabolicGroupCoordinates p u l (fam.isUnipotentRadical J) a hM
          (fam.isCompatible J).splitComponent hK.isCompact ((n, (b, m)), k)).val = _
        rw [normOneRelativeParabolicGroupCoordinates_val, mul_assoc, mul_assoc]
        rfl, hN]
    simp_rw [hval]
    rw [integral_const_mul, integral_conj, fam.integral_radicalFundamentalDomain_eq J]
    rfl
  obtain ⟨havg, heq⟩ := integral_shell_eq_integral_average ((dn).restrict fdN)
    (da.withDensity (relativePositiveDensity p l a)) ((Measure.haar : Measure M₁).restrict fdM)
    (compactHaarProbability F G K hK.isCompact) hI g hgz
  have hδ : Measurable (relativePositiveDensity p l a) :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
  have hW : MeasurePreserving (eB).symm.toMeasurableEquiv
      ((c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))).withDensity
        (fam.relativeSplitCoordinateDensity J))
      (da.withDensity (relativePositiveDensity p l a)) :=
    measurePreserving_withDensity_comp hchart hδ
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hW.quasiMeasurePreserving.ae havg.prod_right_ae
    have h2 := (ae_withDensity_iff (fam.measurable_relativeSplitCoordinateDensity J)).mp h1
    refine (ae_of_ae_nnreal_smul hc h2).mono fun x hx => hx ?_
    rw [fam.relativeSplitCoordinateDensity_eq J x]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · have hp := hW.integrable_comp_of_integrable havg.integral_prod_left
    have hw := (integrable_withDensity_iff_integrable_smul'
      (fam.measurable_relativeSplitCoordinateDensity J) (Filter.Eventually.of_forall (fun x => by
        rw [fam.relativeSplitCoordinateDensity_eq J x]
        exact ENNReal.ofReal_lt_top))).mp hp
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hw
  · rw [hE]
    refine heq.trans ?_
    exact fam.integral_relativePositive_eq_coroot J da hchart
      (fun b => ∫ y, g b y ∂(fam.leviCompactMeasure J hK))

end Langlands.Global.StandardParabolicFamily
