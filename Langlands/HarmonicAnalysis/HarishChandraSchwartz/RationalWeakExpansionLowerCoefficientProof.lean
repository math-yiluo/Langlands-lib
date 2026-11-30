import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularPointInputs

/-! # Lower orbit coefficients on the fixed compact pictures -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

section Dynamic

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (hH : IsConnectedReductive H) (θ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H)
  {K : OpenSubgroup (RationalPoint F H.X)} (hK : IsCompact (K : Set (RationalPoint F H.X)))
  (hPK : ∀ g : RationalPoint F H.X,
    ∃ p : parabolic θ, ∃ k : K, g = (p : RationalPoint F H.X) * (k : RationalPoint F H.X))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi θ))
  (C : Subgroup (levi θ)) [C.Normal] (hC : C ≤ Subgroup.center (levi θ))
  [MeasurableSpace (levi θ ⧸ C)] (μH : Measure (levi θ ⧸ C)) [μH.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μH)

local notation "νθ" => leviNormCharacters θ
set_option quotPrecheck false in
local notation "eθ" => (DynamicInducedOrbit.leviUnitaryCoordinates hH θ).toMulEquiv

private def dynamicCompactCoefficient (χ : unramifiedCharacters νθ) :
    ProductInducedCompactPicture (decomposition θ) K π.obj →ₗ[ℂ]
      LocallyConstant (RationalPoint F H.X) ℂ :=
  CompactInduction.coefficientMap (decomposition θ) (radical_isClosed θ)
      (π.obj.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker νθ χ)) K hK
      (DynamicOppositeCanonicalScalar.parabolic_isClosed θ)
      (DynamicOppositeCanonicalScalar.projection_continuous θ)
      (fun g => by
        obtain ⟨p, k, h⟩ := hPK g
        exact ⟨p, p.property, k, k.property, h⟩)
      (fun g => RationalPointFamily.rationalReductiveUnimodularity F H hH standardCocharacter g)
      (DynamicInducedOrbit.parabolic_modularCharacter_eq hH θ)
      ((SmoothRep.isAdmissible_twist_iff _ _ _).mpr π.property.2) ∘ₗ
    (productInducedCompactEquiv νθ (decomposition θ) K
      (DynamicOppositeCanonicalScalar.parabolic_isClosed θ) hK
      (DynamicInducedOrbit.leviNormCharacters_continuous θ)
      (DynamicOppositeCanonicalScalar.projection_continuous θ) (radical_isClosed θ) hPK
      χ π.obj).symm.toLinearEquiv.toLinearMap

set_option maxHeartbeats 1200000 in
private theorem dynamicOrbitCoefficientMap_torus
    (q : DynamicInducedOrbit.inducedSmoothOrbitSections hH θ hK hPK π)
    (w : Fin (rationalImageRank (parameterScheme θ)) → Circle) :
    DynamicInducedOrbit.inducedOrbitCoefficientMap hH θ hK hPK π C hC μH hsq q
        (discreteSeriesOrbitMap C hC μH νθ (discreteSeriesClass C hC μH π hsq) ((eθ).symm w)) =
      dynamicCompactCoefficient hH θ hK hPK π (unitaryTorusParameter νθ eθ w)
        (dynamicSectionCompactPicture hH θ hK hPK π q w) := by
  let A := unitaryOrbitParameterRepresentative νθ π eθ w
  let chart := (productInducedCompactEquiv νθ (decomposition θ) K
    (DynamicOppositeCanonicalScalar.parabolic_isClosed θ) hK
    (DynamicInducedOrbit.leviNormCharacters_continuous θ)
    (DynamicOppositeCanonicalScalar.projection_continuous θ) (radical_isClosed θ) hPK
    (unitaryTorusParameter νθ eθ w) π.obj).toLinearEquiv
  let coeff := unitaryOrbitRepresentativeCoefficientMap (decomposition θ) (radical_isClosed θ)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed θ) K hK hPK
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F H hH standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hH θ) νθ π
    (DynamicOppositeCanonicalScalar.projection_continuous θ) A
  let value := q.val A
  change _ = coeff (chart.symm (chart value))
  have h := unitaryOrbitCoefficientMap_parameter (decomposition θ) (radical_isClosed θ)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed θ) K hK hPK
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F H hH standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hH θ) νθ π
    (DynamicInducedOrbit.leviNormCharacters_continuous θ)
    (DynamicOppositeCanonicalScalar.projection_continuous θ) C hC μH hsq eθ q w
  exact h.trans (congrArg coeff (chart.symm_apply_apply value)).symm

set_option maxHeartbeats 1200000 in
private theorem dynamicOrbitCoefficientMap_compact
    (q : DynamicInducedOrbit.inducedSmoothOrbitSections hH θ hK hPK π)
    (z : unitaryUnramifiedCharacters νθ) (χ : unramifiedCharacters νθ)
    (hχ : unitaryUnramifiedInclusion νθ z = χ) :
    DynamicInducedOrbit.inducedOrbitCoefficientMap hH θ hK hPK π C hC μH hsq q
        (discreteSeriesOrbitMap C hC μH νθ (discreteSeriesClass C hC μH π hsq) z) =
      dynamicCompactCoefficient hH θ hK hPK π χ
        (dynamicSectionCompactPicture hH θ hK hPK π q (eθ z)) := by
  let w := eθ z
  let orbit := discreteSeriesOrbitMap C hC μH νθ (discreteSeriesClass C hC μH π hsq)
  let coeff := DynamicInducedOrbit.inducedOrbitCoefficientMap hH θ hK hPK π C hC μH hsq q
  have hcoord : (eθ).symm w = z := (eθ).symm_apply_apply z
  have hparam : unitaryTorusParameter νθ eθ w = χ :=
    (congrArg (unitaryUnramifiedInclusion νθ) hcoord).trans hχ
  have hleft := congrArg (fun t => coeff (orbit t)) hcoord
  have hright := congrArg (fun t => dynamicCompactCoefficient hH θ hK hPK π t
    (dynamicSectionCompactPicture hH θ hK hPK π q w)) hparam
  exact hleft.symm.trans ((dynamicOrbitCoefficientMap_torus hH θ hK hPK π C hC μH hsq q w).trans hright)

end Dynamic

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option maxHeartbeats 1200000 in
/-- The lower orbit coefficient is the coefficient of its section's compact picture. -/
theorem lowerCoefficientCompactPicture : LowerCoefficientCompactPictureStatement
    hG hi hν I I' hζ sc hs π mu hsq hRefl hCST R PM := by
  intro s Ψ χ m
  rw [lowerOrbitMap_orbitMap]
  let n := R.normalizer s
  let hn := R.levi_le s
  let θ := lowerCocharacter i ν (rootSet i ν I') ζ n
  let πL := lowerRepresentation hG hi hν I I' hζ n hn π
  let KL := lowerK hG hi hν I I' hζ n hn hRefl hCST π (PM s)
  have hKL := lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π (PM s)
  have hPKL := lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π (PM s)
  let CL := lowerCentral hG hi hν I I' hζ n hn CM
  let : CL.Normal := lowerCentral_normal hG hi hν I I' hζ n hn CM
  let : MeasurableSpace (levi θ ⧸ CL) :=
    lowerQuotientMeasurableSpace hG hi hν I I' hζ n hn CM
  let muL := lowerMeasure hG hi hν I I' hζ n hn CM mu
  have : muL.IsHaarMeasure := lowerMeasure_isHaarMeasure hG hi hν I I' hζ n hn CM mu
  let z := lowerCharacterConjugation hG hi hν I I' hζ n hn χ
  let χL := lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn ⟨χ.val, χ.property.1⟩
  have hχ : unitaryUnramifiedInclusion (leviNormCharacters θ) z = χL := by
    apply Subtype.ext
    apply DFunLike.ext
    intro l
    exact (lowerCharacterConjugation_apply hG hi hν I I' hζ n hn χ l).trans
      (lowerUnramifiedCharacterConjugation_apply hG hi hν I I' hζ n hn ⟨χ.val, χ.property.1⟩ l).symm
  have hmap : dynamicCompactCoefficient (H := 𝐋) (K := KL) hM' θ hKL hPKL πL χL =
      lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π (PM s) χ := by
    rfl
  have h := dynamicOrbitCoefficientMap_compact (H := 𝐋) (K := KL) hM' θ
    hKL hPKL πL
    CL
    (lowerCentral_le_center hG hi hν I I' hζ n hn CM hCM)
    muL
    (lowerRepresentation_isSquareIntegrable hG hi hν I I' hζ n hn CM hCM mu π hsq) Ψ
    z χL hχ
  have hcoeff := h.trans (LinearMap.congr_fun hmap _)
  have hpoint := congrArg (fun f : LocallyConstant (RationalPoint F 𝐋.X) ℂ => f m) hcoeff
  with_reducible_and_instances exact hpoint

end Langlands.HarishChandraSchwartz.WeakExpansion
