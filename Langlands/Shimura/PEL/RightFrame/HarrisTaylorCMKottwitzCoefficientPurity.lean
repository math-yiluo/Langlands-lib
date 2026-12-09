import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides
import Langlands.Shimura.PEL.HarrisKottwitzAdicSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius
import Langlands.Geometry.EtaleSmoothProperPurity

/-! # Purity and Frobenius specialization for the Harris coefficients

The three propositions concern the Harris coefficient system on the closed fibre of a smooth
proper model, its reduction system over a single coefficient place, and the geometric
Frobenius on the fixed vectors of level cohomology. See
`HarrisTaylorCMKottwitzCoefficientPurity.md` for the sources and the relation to level purity.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

set_option hygiene false in
/-- The Hecke element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K_λ`. -/
local notation "heckeElement(" s ", " c ")" =>
  levelHeckeCombination (inverseOpposite U.obj) (FiniteCompletion K lam.1) s c

set_option hygiene false in
/-- The finite-adelic test function `h * (f ⊗ 1_{K^{p₀}})`, with values sent to `ℂ` by `ι`. -/
local notation "finiteTest(" ι ", " s ", " c ", " f ")" =>
  KottwitzGlobal.heckeConvolution ι heckeElement(s, c)
    (KottwitzGlobal.splitLocalTest D.rationalInvolution p₀ Kaway f)

set_option hygiene false in
/-- `|ker¹(ℚ, G)|` for the rational similitude group `G`. -/
local notation "hasseKernelCard" =>
  ((Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℕ) : ℂ)

set_option hygiene false in
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i

set_option hygiene false in
/-- The operator of `γ ∈ Gal(F̄/F)` on the vectors `N^i_λ` fixed by the ordinary level of `U`. -/
local notation "levelGaloisOperator(" i ", " γ ")" =>
  (fixedVectorsHeckeMap KU ((towerScalars(i, FiniteCompletion K lam.1)).ρ γ).asHom).restrictScalars
    (FiniteCompletion K lam.1)

set_option hygiene false in
/-- The level `U` of the CM tower over `F`, as an object over `Spec F`. -/
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
  (chosenCMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)).obj U

set_option hygiene false in
/-- The torsion coefficient system of `ρ` at the level `U`, over `R = HarrisCoefficientIntegers K ℓ`. -/
local notation "systemAt(" ℓ ")" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
  (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U)

set_option hygiene false in
/-- The restriction of the coefficients of a model `M` at `v` to the closed fibre. -/
local notation "closedSystem(" v ", " ℓ ", " M ")" =>
  (M).coefficients ⋙ EtaleInverseImage.inverseImage (pullback.fst (M).model.hom
    (Spec.map (CommRingCat.ofHom
      (IsLocalRing.residue (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v)))))
    (HarrisCoefficientIntegers K ℓ)

open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Geometry.EtaleSmoothProperPurity
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

/-! ## Pointwise purity of the coefficient system -/

/-- **Pointwise purity of the Harris coefficient system on a model.** The pointwise weight
calculation is in Kottwitz, Invent. Math. 108 (1992), §5, printed p. 661, using the Weil
absolute values for abelian varieties (Mumford, *Abelian Varieties*, 2nd ed., §21, printed
pp. 203–206). Let the central scalars `t ∈ K^×` act on `W` by `t ^ w`. For every finite
place `v` of `F`, every coefficient prime `ℓ`, every smooth proper model `M` at `v` of the
torsion coefficient system of `ρ` at the level `U` and every coefficient place `λ` above `ℓ`,
the restriction of the coefficients of `M` to the closed fibre at `v` is pointwise pure of weight
`w`, read through the projection `R → K_λ`. The stalk calculation on the PEL model uses
the coefficient representation on the Frobenius of the abelian variety at the point
(Kottwitz, J. Amer. Math. Soc. 5 (1992), §16, printed pp. 433–434). -/
def CMHarrisCoefficientPointwisePurityStatement : Prop :=
  ∀ (w : ℤ)
    (_hw : ∀ (g : (D.rationalInvolution.baseChange K).similitudes) (t : Kˣ),
      ((g.1.1 : K ⊗[ℚ] A) = algebraMap K (K ⊗[ℚ] A) t) →
        ∀ x : W, ρ.rationalAction g x = ((t : K) ^ w) • x)
    (v : Global.FinitePlace F) (ℓ : Global.FinitePlace ℚ)
    (M : CMHarrisCoefficientModel v levelOver systemAt(ℓ)) (lam : FinitePlacesAbove K ℓ),
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    IsPointwisePure (placeClosedFibreStructure v M.model.hom)
      (placeGeometricSpecialToClosedFibre v M.model.hom)
      (placeGeometricSpecialToResidueClosure v M.model.hom)
      closedSystem(v, ℓ, M) (FiniteCompletion K lam.1) w

/-! ## Projection to one coefficient place -/

/-- **Projection of the coefficient system to one coefficient place.** The ring
`R = HarrisCoefficientIntegers K ℓ` is the product of the rings `𝒪_λ` over the places `λ` above
`ℓ`, and the `r`-th level of the coefficients of a model is annihilated by `ℓ ^ r`. For every
model `M` at `v` and every `λ` there is a lisse reduction system `L` over `𝒪_λ` on the closed
fibre (level `n` is the `(n + 1)`-st reduction of the `λ`-component of the level `r(n)` with
`ℓ ^ r(n) ∈ 𝔪_λ^(n+1)`) such that pointwise purity of weight `w` of the closed system, read
through `R → K_λ`, gives that of `L`, and for every lift `F_j` of the `j`-th power of the
Frobenius the operators on `K_λ ⊗_{𝒪_λ} lim_n H^i(X̄, L_n)` and `K_λ ⊗_R lim_r H^i(X̄, M_r)`
have the same complex eigenvalues through every `ι : K_λ → ℂ`. -/
def CMHarrisCoefficientLambdaReductionStatement : Prop :=
  ∀ (v : Global.FinitePlace F) (ℓ : Global.FinitePlace ℚ)
    (M : CMHarrisCoefficientModel v levelOver systemAt(ℓ)) (lam : FinitePlacesAbove K ℓ),
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    ∃ Llam : ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf (placeClosedFibre v M.model.hom)
        (CoefficientIntegers lam.1),
      IsLisseReductionSystem Llam ∧
      (∀ w : ℤ, IsPointwisePure (placeClosedFibreStructure v M.model.hom)
          (placeGeometricSpecialToClosedFibre v M.model.hom)
          (placeGeometricSpecialToResidueClosure v M.model.hom)
          closedSystem(v, ℓ, M) (FiniteCompletion K lam.1) w →
        IsPointwisePure (placeClosedFibreStructure v M.model.hom)
          (placeGeometricSpecialToClosedFibre v M.model.hom)
          (placeGeometricSpecialToResidueClosure v M.model.hom)
          Llam (FiniteCompletion K lam.1) w) ∧
      ∀ [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf
          (placeGeometricSpecialFibre v M.model.hom) (HarrisCoefficientIntegers K ℓ))]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf
          (placeGeometricSpecialFibre v M.model.hom) (CoefficientIntegers lam.1))]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (CoefficientIntegers lam.1))]
        (j : ℕ) (Fj : placeGeometricSpecialFibre v M.model.hom ⟶
          placeGeometricSpecialFibre v M.model.hom)
        (hFj : Fj ≫ placeGeometricSpecialToClosedFibre v M.model.hom =
          placeGeometricSpecialToClosedFibre v M.model.hom ≫
            End.asHom (End.of (placeClosedFibreStructure v M.model.hom).modelFrobenius ^ j)),
        Fj ≫ placeGeometricSpecialToResidueClosure v M.model.hom =
          placeGeometricSpecialToResidueClosure v M.model.hom →
        let pr := placeGeometricSpecialToClosedFibre v M.model.hom
        let f₀ := placeClosedFibreStructure v M.model.hom
        let R := HarrisCoefficientIntegers K ℓ
        let Olam := CoefficientIntegers lam.1
        let S₀ := closedSystem(v, ℓ, M) ⋙ EtaleInverseImage.inverseImage pr R
        let φ₀ : S₀ ⋙ EtaleInverseImage.inverseImage Fj R ⟶ S₀ :=
          (Functor.associator closedSystem(v, ℓ, M) (EtaleInverseImage.inverseImage pr R)
            (EtaleInverseImage.inverseImage Fj R)).hom ≫
          Functor.whiskerLeft closedSystem(v, ℓ, M) (frobeniusCoefficient (𝒪 := R) f₀ pr Fj j hFj)
        let Slam := Llam ⋙ EtaleInverseImage.inverseImage pr Olam
        let φlam : Slam ⋙ EtaleInverseImage.inverseImage Fj Olam ⟶ Slam :=
          (Functor.associator Llam (EtaleInverseImage.inverseImage pr Olam)
            (EtaleInverseImage.inverseImage Fj Olam)).hom ≫
          Functor.whiskerLeft Llam (frobeniusCoefficient (𝒪 := Olam) f₀ pr Fj j hFj)
        ∀ (ι : FiniteCompletion K lam.1 →+* ℂ) (i : ℕ) (z : ℂ),
          letI : _root_.Algebra (FiniteCompletion K lam.1) ℂ := ι.toAlgebra
          (Module.End.HasEigenvalue (LinearMap.baseChange ℂ
              ((limMap (frobeniusOperator (S := Slam) i φlam)).hom.baseChange
                (FiniteCompletion K lam.1))) z ↔
            Module.End.HasEigenvalue (LinearMap.baseChange ℂ
              ((limMap (frobeniusOperator (S := S₀) i φ₀)).hom.baseChange
                (FiniteCompletion K lam.1))) z)

/-! ## Specialization of the level Frobenius -/

/-- **Specialization of the Frobenius on the level cohomology.** Assume that `A` is a division
algebra. For every finite place `v` of `F`, every coefficient prime `ℓ`, every model `M` at `v`
of the coefficient system of `ρ` at the level `U`, every coefficient place `λ` above `ℓ`, every
`ι : K_λ → ℂ` and every degree `i`, the chosen geometric Frobenius at `v` on `N^i_λ` and the
Frobenius `F_1` of the closed fibre on `K_λ ⊗_R lim_r H^i(X̄, M_r)` have the same complex
eigenvalues through `ι`. It is assembled from the fixed-vector comparison
(`cmHarrisLambdaTowerAdmissibleContinuous`), the Galois-equivariant fixed leg
`cmHarrisLambdaTowerFixedLeg` and `cmHarrisLambdaSpecializationIso_geometricFrobenius`, with the
identification of the coefficients pulled back along the special-fibre projection with the
closed system pulled back along `pr` (`placeGeometricSpecialToClosedFibre_fst`). -/
def CMHarrisLevelFrobeniusSpecializationStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (v : Global.FinitePlace F)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (M : CMHarrisCoefficientModel v levelOver systemAt(ℓ)) (lam : FinitePlacesAbove K ℓ)
    [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf
      (placeGeometricSpecialFibre v M.model.hom) (HarrisCoefficientIntegers K ℓ))],
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    let pr := placeGeometricSpecialToClosedFibre v M.model.hom
    let f₀ := placeClosedFibreStructure v M.model.hom
    let R := HarrisCoefficientIntegers K ℓ
    let F₁ := placeGeometricSpecialFrobenius v M.model.hom 1
    let S₀ := closedSystem(v, ℓ, M) ⋙ EtaleInverseImage.inverseImage pr R
    let φ₀ : S₀ ⋙ EtaleInverseImage.inverseImage F₁ R ⟶ S₀ :=
      (Functor.associator closedSystem(v, ℓ, M) (EtaleInverseImage.inverseImage pr R)
        (EtaleInverseImage.inverseImage F₁ R)).hom ≫
      Functor.whiskerLeft closedSystem(v, ℓ, M) (frobeniusCoefficient (𝒪 := R) f₀ pr F₁ 1
        (placeGeometricSpecialFrobenius_closed v M.model.hom 1))
    ∀ (ι : FiniteCompletion K lam.1 →+* ℂ) (i : ℕ) (z : ℂ),
      letI : _root_.Algebra (FiniteCompletion K lam.1) ℂ := ι.toAlgebra
      (Module.End.HasEigenvalue (LinearMap.baseChange ℂ (levelGaloisOperator(i, frobAt(v)))) z ↔
        Module.End.HasEigenvalue (LinearMap.baseChange ℂ
          ((limMap (frobeniusOperator (S := S₀) i φ₀)).hom.baseChange
            (FiniteCompletion K lam.1))) z)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
