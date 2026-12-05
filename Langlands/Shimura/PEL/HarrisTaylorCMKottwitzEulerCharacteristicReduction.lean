import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzEulerCharacteristic
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityStatement
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement
import Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicStatement
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckeScalarComparison
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckeSelfExtension
import Langlands.Shimura.LevelHeckeHomFinrank

/-! # Kottwitz's Euler–Poincaré integrality on the Harris CM tower from Matsushima's formula

The integrality `CMHarrisKottwitzEulerCharacteristicStatement` follows from four statements:

* the complex uniformization `CMHarrisComplexUniformizationStatement` of the tower by copies,
  indexed by a finite set `I`, of the complex Shimura varieties;
* the comparison `CMHarrisLambdaBettiNaturalityStatement` of `λ`-adic and Betti cohomology;
* Matsushima's formula `CMHarrisBettiTowerMatsushimaStatement` for the complexified Betti tower;
* Kottwitz's integrality `CMHarrisAutomorphicKottwitzEulerCharacteristicStatement` for the
  automorphic forms.

In each degree the dimension of the `λ`-adic Hecke multiplicity space equals the dimension of
the Hecke multiplicity space of `π_f` in the Betti tower with coefficients in `K`. By scalar
extension to `ℂ` and Matsushima's formula, this is `|I|` times the dimension of the automorphic
Hecke multiplicity space.

* `finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul`;
* `cmHarrisKottwitzEulerCharacteristic_of_statements`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.AlgebraicGeometry KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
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
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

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
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The Hecke multiplicity space `W^i(π_f)_λ`. -/
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
/-- The representation of `GG(𝔸_f)` on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. -/
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i

/-! ### Extending a tower to its own coefficient field -/

section SelfExtension

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {F' M : Type} [Field F'] [Field M]
  (H : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} M) (Field.absoluteGaloisGroup F'))
  (hH : IsLevelTrivial H)
  {V : Type} [AddCommGroup V] [Module M V] (τ : Representation M σ.FiniteAdelicPoints V)

/-- Extending a tower to its own coefficient field does not change the dimension of the level
Hecke multiplicity space. -/
theorem finrank_towerHeckeMultiplicity_self (U' : σ.SmallLevelCategory) :
    Module.finrank M (towerHeckeMultiplicity M H hH τ U').V =
      Module.finrank M (fixedVectors τ (inverseOpposite U'.obj).subgroup →ₗ[
        LevelHeckeAlgebra M (inverseOpposite U'.obj).subgroup]
        fixedVectors (towerAction H hH).V.representation (inverseOpposite U'.obj).subgroup) :=
  (homCongrRight (k := M) (X := fixedVectors τ (inverseOpposite U'.obj).subgroup)
    (fixedVectorsSelfExtensionHeckeEquiv (towerAction H hH).V.representation
      (inverseOpposite U'.obj).subgroup)).finrank_eq

end SelfExtension

/-! ### Matsushima's formula and the copies -/

section Copies

variable {R G : Type*} [Field R] [Group G] (H : Subgroup G)
  {I Z : Type*} [Fintype I] {M : Z → Type*} [∀ z, AddCommGroup (M z)] [∀ z, Module R (M z)]
  {p : ∀ z, Submodule R (M z)} (σ : ∀ z, Representation R G (M z ⧸ p z))
  {X : Type*} [AddCommGroup X] [Module (LevelHeckeAlgebra R H) X]

/-- If a representation `π` is equivalent to the direct sum of `|I|` copies of the direct sum of
representations `σ z` on quotient modules, the Hecke Hom space into the fixed vectors of `π` has
`|I|` times the dimension of the Hecke Hom space into the fixed vectors of `⨁_z σ z`. -/
theorem finrank_heckeHom_fixedVectors_of_equiv_quotientDirectSum_copies
    {V : Type*} [AddCommGroup V] [Module R V] {π : Representation R G V}
    (e : π.Equiv (Representation.directSum fun q : I × Z => σ q.2)) :
    Module.finrank R (X →ₗ[LevelHeckeAlgebra R H] fixedVectors π H) =
      Nat.card I *
        Module.finrank R (X →ₗ[LevelHeckeAlgebra R H] quotientDirectSumFixedVectors σ H) := by
  rw [Nat.card_eq_fintype_card]
  exact ((homCongrRight (k := R) (X := X)
      (@fixedVectorsHeckeEquiv R G V _ _ _ _ _ (quotientDirectSumAddCommGroup fun q : I × Z =>
        p q.2) _ _ _ e H)).finrank_eq).trans
    (finrank_heckeHom_quotientDirectSumFixedVectors_copies H σ)

end Copies

/-! ### The dimension of the `λ`-adic multiplicity space in each degree -/

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Given the complex uniformization by copies indexed by `I`, the `λ`-adic–Betti comparison and
Matsushima's formula, the `λ`-adic Hecke multiplicity space `W^i(π_f)_λ` in degree `i` has
dimension `|I|` times the dimension of `Hom_{H(K_U)}((π_f ⊗_K ℂ)^{K_U}, M^i_{K_U})`, where
`M^i_{K_U}` is the space of `K_U`-fixed vectors in `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, for any
embedding `K → ℂ`. -/
theorem finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul
    (u : uniformization) (hdiv : D.IsDivision)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid)
    (hMat : CMHarrisBettiTowerMatsushimaStatement D C ρ) [Algebra K ℂ]
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (hπ : Langlands.IsAdmissible πf)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ) :
    Module.finrank (FiniteCompletion K lam.1) (heckeMultiplicity(i)).V =
      Nat.card u.index * Module.finrank ℂ
        (fixedVectors (baseChangeRepresentation ℂ πf) (inverseOpposite U.obj).subgroup →ₗ[
          LevelHeckeAlgebra ℂ (inverseOpposite U.obj).subgroup]
          quotientDirectSumFixedVectors (fun χ : positiveRealScalars →* ℂˣ =>
            automorphicCohomology(χ, i)) (inverseOpposite U.obj).subgroup) := by
  have := u.finite_index
  let := Fintype.ofFinite u.index
  let J := inverseOpposite U.obj
  let B := cmHarrisBettiComponentLevelCohomology D C ρ u.index i
  let hB := isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ u.index i
  let H := cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i
  let hH := isLevelTrivial_cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
    lam i
  let e := (hnat u hdiv ℓ lam i).some
  let α : B ⋙ ModuleCat.extendScalars (algebraMap K (FiniteCompletion K lam.1)) ≅
      H ⋙ Action.forget (ModuleCat.{0} (FiniteCompletion K lam.1))
        (Field.absoluteGaloisGroup F) := e.symm
  let HC := cmHarrisComplexBettiLevelCohomology D C ρ u.index i
  let hHC := isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ u.index i
  let αC : B ⋙ ModuleCat.extendScalars (algebraMap K ℂ) ≅
      HC ⋙ Action.forget (ModuleCat.{0} ℂ) (PUnit : Type) :=
    eqToIso (congrArg (fun T => B ⋙ T) (extensionUsingAlgebra_eq (k := K) (L := ℂ)).symm)
  let : Module.Finite K (fixedVectors πf J.subgroup) := hπ.2 J.openSubgroup
  -- The `λ`-adic multiplicity space and the Betti multiplicity space over `K`.
  have hLambda : Module.finrank (FiniteCompletion K lam.1)
      (fixedVectors (baseChangeRepresentation (FiniteCompletion K lam.1) πf) J.subgroup →ₗ[
        LevelHeckeAlgebra (FiniteCompletion K lam.1) J.subgroup]
          fixedVectors (towerAction H hH).V.representation J.subgroup) =
      Module.finrank K (fixedVectors πf J.subgroup →ₗ[LevelHeckeAlgebra K J.subgroup]
        fixedVectors (towerAction (B ⋙ trivialModuleAction K)
          (isLevelTrivial_trivialModuleAction B hB)).V.representation J.subgroup) :=
    finrank_heckeHom_of_baseChange (k := K) (L := FiniteCompletion K lam.1)
      (X := fixedVectors πf J.subgroup)
      (Y := fixedVectors (towerAction (B ⋙ trivialModuleAction K)
          (isLevelTrivial_trivialModuleAction B hB)).V.representation J.subgroup)
      (XL := fixedVectors (baseChangeRepresentation (FiniteCompletion K lam.1) πf) J.subgroup)
      (YL := fixedVectors (towerAction H hH).V.representation J.subgroup) J
      (LevelHecke.fixedVectorsBaseChangeEquiv (FiniteCompletion K lam.1) πf hπ.1 J.subgroup)
      (towerFixedVectorsBaseChangeEquivOfIso B H hB hH U α)
      (LevelHecke.fixedVectorsBaseChangeEquiv_doubleCoset (FiniteCompletion K lam.1) πf hπ.1 J)
      (towerFixedVectorsBaseChangeEquivOfIso_doubleCoset B H hB hH U α)
  -- The complex Betti multiplicity space and the Betti multiplicity space over `K`.
  have hComplex : Module.finrank ℂ
      (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup →ₗ[
        LevelHeckeAlgebra ℂ J.subgroup]
          fixedVectors (towerAction HC hHC).V.representation J.subgroup) =
      Module.finrank K (fixedVectors πf J.subgroup →ₗ[LevelHeckeAlgebra K J.subgroup]
        fixedVectors (towerAction (B ⋙ trivialModuleAction K)
          (isLevelTrivial_trivialModuleAction B hB)).V.representation J.subgroup) :=
    finrank_heckeHom_of_baseChange (k := K) (L := ℂ)
      (X := fixedVectors πf J.subgroup)
      (Y := fixedVectors (towerAction (B ⋙ trivialModuleAction K)
          (isLevelTrivial_trivialModuleAction B hB)).V.representation J.subgroup)
      (XL := fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup)
      (YL := fixedVectors (towerAction HC hHC).V.representation J.subgroup) J
      (LevelHecke.fixedVectorsBaseChangeEquiv ℂ πf hπ.1 J.subgroup)
      (towerFixedVectorsBaseChangeEquivOfIso B HC hB hHC U αC)
      (LevelHecke.fixedVectorsBaseChangeEquiv_doubleCoset ℂ πf hπ.1 J)
      (towerFixedVectorsBaseChangeEquivOfIso_doubleCoset B HC hB hHC U αC)
  -- Matsushima's formula and the `I` copies.
  let eM := (hMat hdiv u.index i).some
  have hMatsushima : Module.finrank ℂ
      (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup →ₗ[
        LevelHeckeAlgebra ℂ J.subgroup]
          fixedVectors (towerAction HC hHC).V.representation J.subgroup) =
      Nat.card u.index * Module.finrank ℂ
        (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup →ₗ[
          LevelHeckeAlgebra ℂ J.subgroup]
          quotientDirectSumFixedVectors (fun χ : positiveRealScalars →* ℂˣ =>
            automorphicCohomology(χ, i)) J.subgroup) :=
    finrank_heckeHom_fixedVectors_of_equiv_quotientDirectSum_copies J.subgroup
      (X := fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup)
      (fun χ : positiveRealScalars →* ℂˣ => automorphicCohomology(χ, i)) eM
  have hrep : baseChangeRepresentation (FiniteCompletion K lam.1) πf =
      (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf := by
    ext g t
    rfl
  rw [hrep] at hLambda
  exact (finrank_towerHeckeMultiplicity_self H hH (τλ) U).trans
    (hLambda.trans (hComplex.symm.trans hMatsushima))

/-! ### The Euler–Poincaré characteristic -/

/-- Kottwitz's Euler–Poincaré integrality on the Harris CM tower follows from the complex
uniformization by copies, the `λ`-adic–Betti comparison, Matsushima's formula for the complex
Betti tower and Kottwitz's integrality for the automorphic forms: if the automorphic
Euler–Poincaré characteristic is `n a`, the `λ`-adic one is `n (|I| a)` for every `λ`. -/
theorem cmHarrisKottwitzEulerCharacteristic_of_statements
    (hu : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid)
    (hMat : CMHarrisBettiTowerMatsushimaStatement D C ρ)
    (hAut : CMHarrisAutomorphicKottwitzEulerCharacteristicStatement D C ρ) :
    CMHarrisKottwitzEulerCharacteristicStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  obtain ⟨u⟩ := hu
  intro hdiv hn hρ V _ _ πf hadm hirr _
  let : Algebra K ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom.toAlgebra
  obtain ⟨a, ha⟩ := hAut hdiv hn hρ πf hadm hirr (inverseOpposite U.obj)
  refine ⟨(Nat.card u.index : ℤ) * a, fun ℓ _ _ lam => ?_⟩
  have hdeg : ∀ i : Fin (2 * (r + 1 - 1) + 1),
      (-1 : ℤ) ^ i.val *
          (Module.finrank (FiniteCompletion K lam.1) (heckeMultiplicity(i.val)).V : ℤ) =
        (Nat.card u.index : ℤ) * ((-1 : ℤ) ^ i.val *
          (Module.finrank ℂ (fixedVectors (baseChangeRepresentation ℂ πf)
            (inverseOpposite U.obj).subgroup →ₗ[LevelHeckeAlgebra ℂ (inverseOpposite U.obj).subgroup]
            quotientDirectSumFixedVectors (fun χ : positiveRealScalars →* ℂˣ =>
              automorphicCohomology(χ, i.val)) (inverseOpposite U.obj).subgroup) : ℤ)) := by
    intro i
    have hi := congrArg (Nat.cast : ℕ → ℤ)
      (finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul (U := U) (u := u) (hdiv := hdiv)
        (hnat := hnat) (hMat := hMat) (πf := πf) (hπ := hadm) (ℓ := ℓ) (lam := lam)
        (i := i.val))
    rw [Nat.cast_mul] at hi
    linear_combination (-1 : ℤ) ^ i.val * hi
  rw [Finset.sum_congr rfl fun i _ => hdeg i, ← Finset.mul_sum, ha]
  ring

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
