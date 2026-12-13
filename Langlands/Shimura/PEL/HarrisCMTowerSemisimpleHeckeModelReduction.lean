import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeModel
import Langlands.Shimura.PEL.HarrisCMBettiTowerSemisimpleProof
import Langlands.Shimura.LevelHeckeSemisimple
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckeScalarComparison
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleProof
import Langlands.Shimura.PEL.HarrisTaylorCMCohomologyDegreeBoundReduction
import Langlands.Geometry.EtaleCohomologicalDimensionProof
import Langlands.AlgebraicGeometry.Modules.SerreVanishing.Dimension
import Langlands.Shimura.PEL.HarrisComplexUniformizationProof

/-!
# The semisimple Hecke model of the Harris CM tower from three inputs

The model `B i` is the space of vectors fixed by the ordinary level `K_U` in the Betti tower
`colim_V (I → H^i(Sh_V(ℂ), W))`. Its comparison with the `λ`-adic tower comes from the
naturality of the `λ`-adic and Betti comparison. Finiteness and vanishing come from the
`λ`-adic side, and semisimplicity descends from the complexified Betti tower.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {k L : Type} [Field k] [Field L] [Algebra k L] {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} k)
  (H : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} L) Γ)
  (hF : IsLevelTrivial F) (hH : IsLevelTrivial H) (U : σ.SmallLevelCategory)

/-- The comparison of fixed vectors after scalar extension intertwines the action of every
element `a` of the level Hecke algebra over `k` with the action of its image over `L`. -/
theorem towerFixedVectorsBaseChangeEquivOfIso_hecke
    (α : F ⋙ ModuleCat.extendScalars (algebraMap k L) ≅
      H ⋙ Action.forget (ModuleCat.{0} L) Γ)
    (a : LevelHeckeAlgebra k (inverseOpposite U.obj).subgroup)
    (t : L ⊗[k] fixedVectors (towerAction (F ⋙ trivialModuleAction k)
      (isLevelTrivial_trivialModuleAction F hF)).V.representation
        (inverseOpposite U.obj).subgroup) :
    towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α
        ((DistribSMul.toLinearMap k _ a).baseChange L t) =
      changeCoefficientRing (inverseOpposite U.obj).subgroup (algebraMap k L) a •
        towerFixedVectorsBaseChangeEquivOfIso F H hF hH U α t := by
  let e := towerRepresentationBaseChangeEquivOfIso F H hF hH α
  let ρF := (towerAction (F ⋙ trivialModuleAction k)
    (isLevelTrivial_trivialModuleAction F hF)).V.representation
  let hs := (towerAction (F ⋙ trivialModuleAction k)
    (isLevelTrivial_trivialModuleAction F hF)).V.isSmooth
  let e₀ := LevelHecke.fixedVectorsBaseChangeEquiv L ρF hs (inverseOpposite U.obj).subgroup
  change fixedVectorsMap e.toIntertwiningMap (inverseOpposite U.obj).subgroup
      (e₀ ((heckeAct ρF (inverseOpposite U.obj).subgroup (inverseOpposite U.obj).subgroup
        a).baseChange L t)) =
    changeCoefficientRing (inverseOpposite U.obj).subgroup (algebraMap k L) a •
      fixedVectorsMap e.toIntertwiningMap (inverseOpposite U.obj).subgroup (e₀ t)
  rw [fixedVectorsBaseChangeEquiv_hecke (M := L) (inverseOpposite U.obj).subgroup ρF hs a t]
  exact fixedVectorsMap_heckeAct e.toIntertwiningMap (inverseOpposite U.obj).subgroup
    (inverseOpposite U.obj).subgroup _ (e₀ t)

end Langlands.Shimura.SmallLevelGaloisTower

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.AlgebraicGeometry

section GeneralRank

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

/-! ## Vanishing of the level cohomology in high degrees -/

/-- If the geometric level `X̄_U = S_U ×_F F̄` has dimension at most `d`, then
`H^i(S_U ×_F F̄, W)_λ = 0` for every `i > 2d`: each torsion stage vanishes by the bound
`cd(X) ≤ 2 dim X` for schemes of finite type over a separably closed field. -/
theorem subsingleton_cmHarrisLambdaCohomology_of_topologicalKrullDim_le
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (d : ℕ)
    (hX : topologicalKrullDim ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U) ≤
        (d : WithBot ℕ∞))
    (i : ℕ) (hi : 2 * d < i) :
    Subsingleton (cmHarrisLambdaCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ ℓ existence geometry (hRigid U) lam
      i).V := by
  have hstage : ∀ r : ℕᵒᵖ,
      Subsingleton ((cmHarrisGeometricGaloisCohomologyAction D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
        (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry
        (hRigid U) i).obj r).V := by
    intro r
    exact EtaleDerivedSections.torsionCohomologicalDimension.{0} (AlgebraicClosure F) _
      ((cmGeometricOverTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q).obj U).hom d hX
      (HarrisCoefficientIntegers K ℓ)
      ((cmHarrisGeometricCoefficientSystem D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ ℓ (harrisCoefficientPrime ℓ)
        (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U)).obj r)
      (harrisCoefficientPrime ℓ ^ r.unop) (pow_ne_zero _ (harrisCoefficientPrime_ne_zero ℓ))
      (cmHarrisGeometricCoefficientSystem_powSMul_eq_zero D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
        (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry
        (hRigid U) r.unop) i hi
  have hlim := subsingleton_limit_action_V _ hstage
  let := harrisCoefficientComponentAlgebra K ℓ lam
  exact subsingleton_tensorProduct_of_right (R := HarrisCoefficientIntegers K ℓ)
    (M := FiniteCompletion K lam.1) hlim

omit [Module.Finite ℚ A] in
/-- The geometric level `X̄_U = S_U ×_F F̄` has finite dimension. -/
theorem exists_topologicalKrullDim_cmGeometricSchemeTower_le :
    ∃ d : ℕ, topologicalKrullDim ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U) ≤
        (d : WithBot ℕ∞) := by
  let X := (cmGeometricOverTower D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q).obj U
  have : CompactSpace ((cmGeometricSchemeTower D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q).obj U) :=
    QuasiCompact.compactSpace_of_compactSpace X.hom
  exact Modules.SerreVanishing.finiteTopologicalDimension X.hom

end GeneralRank

/-! ## The reduction

The complexified Betti tower is defined for `D` of rank `r + 1`; every `D` has rank at least
`2`, so this covers all cases. -/

section SuccRank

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

/-- The Betti tower `colim_V (I → H^i(Sh_V(ℂ), W))` over `K` with its smooth action of the
finite-adelic points `G(A_f)`. -/
abbrev cmHarrisBettiComponentTowerRepresentation (I : Type) (i : ℕ) :=
  (towerAction (cmHarrisBettiComponentLevelCohomology D C ρ I i ⋙ trivialModuleAction K)
    (isLevelTrivial_trivialModuleAction _
      (isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ I i))).V.representation


/-- **The semisimple Hecke model from three inputs.** Assume a complex uniformization of the
tower, the naturality of the `λ`-adic and Betti comparison, and the semisimplicity of the
complexified Betti tower. Then the tower has a semisimple Hecke model over `K`: the vectors
fixed by `K_U` in the Betti tower `colim_V (I → H^i(Sh_V(ℂ), W))`. -/
theorem cmHarrisTowerSemisimpleHeckeModel_of_inputs
    (hU : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid)
    (hss : CMHarrisComplexBettiTowerSemisimpleStatement D C ρ) :
    CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv
  obtain ⟨u⟩ := hU
  have := u.finite_index
  by_cases hex : ∃ ℓ : Global.FinitePlace ℚ, Nonempty (derivedInstances(ℓ)) ∧
      Nonempty (HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ)))
  swap
  · refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => by
        change IsSemisimpleModule _ PUnit
        exact (isSemisimpleModule_iff _ _).mpr Subsingleton.instComplementedLattice,
      fun _ _ => inferInstance, ?_⟩
    intro ℓ inst₁ inst₂ lam i
    exact absurd ⟨ℓ, ⟨inst₁⟩, ⟨inst₂⟩⟩ hex
  obtain ⟨ℓ₀, ⟨inst₁⟩, ⟨inst₂⟩⟩ := hex
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_cmGeometricSchemeTower_le D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U
  have hcmp : ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      ∃ e : FiniteCompletion K lam.1 ⊗[K]
          fixedVectors (cmHarrisBettiComponentTowerRepresentation D C ρ u.index i) KU ≃ₗ[
            FiniteCompletion K lam.1]
          fixedVectors (cmHarrisLambdaTowerCohomology D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality
            dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
            geometry hRigid lam i).V.representation KU,
        ∀ (a : LevelHeckeAlgebra K KU)
          (t : FiniteCompletion K lam.1 ⊗[K]
            fixedVectors (cmHarrisBettiComponentTowerRepresentation D C ρ u.index i) KU),
          e ((DistribSMul.toLinearMap K _ a).baseChange (FiniteCompletion K lam.1) t) =
            changeCoefficientRing KU (algebraMap K (FiniteCompletion K lam.1)) a • e t := by
    intro ℓ _ _ lam i
    obtain ⟨α⟩ := hnat u hdiv ℓ lam i
    exact ⟨towerFixedVectorsBaseChangeEquivOfIso _ _
        (isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ u.index i)
        (isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
          geometry hRigid lam i) U α.symm,
      towerFixedVectorsBaseChangeEquivOfIso_hecke _ _ _ _ U α.symm⟩
  have hadm := fun (lam : FinitePlacesAbove K ℓ₀) (i : ℕ) =>
    cmHarrisLambdaTowerAdmissibleContinuous D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ₀ ρ existence geometry hRigid lam i hdiv
  obtain ⟨lam₀⟩ : Nonempty (FinitePlacesAbove K ℓ₀) := inferInstance
  refine ⟨2 * d,
    fun i => fixedVectors (cmHarrisBettiComponentTowerRepresentation D C ρ u.index i) KU,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ?_, ?_, ?_, hcmp⟩
  · intro i
    obtain ⟨e, -⟩ := hcmp ℓ₀ lam₀ i
    have hfin := (hadm lam₀ i).2.1.2 (inverseOpposite U.obj).openSubgroup
    exact finite_of_finite_baseChange (FiniteCompletion K lam₀.1) (Module.Finite.equiv e.symm)
  · intro i
    let : Algebra K ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom.toAlgebra
    let Bc := cmHarrisBettiComponentLevelCohomology D C ρ u.index i
    let hB := isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ u.index i
    let HC := cmHarrisComplexBettiLevelCohomology D C ρ u.index i
    let hHC := isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ u.index i
    let αC : Bc ⋙ ModuleCat.extendScalars (algebraMap K ℂ) ≅
        HC ⋙ Action.forget (ModuleCat.{0} ℂ) (PUnit : Type) :=
      eqToIso (congrArg (fun T => Bc ⋙ T) (extensionUsingAlgebra_eq (k := K) (L := ℂ)).symm)
    have h₁ := hss hdiv u.index i
    have h₂ := isSemisimpleRepresentation_of_equiv
      (towerRepresentationBaseChangeEquivOfIso Bc HC hB hHC αC) h₁
    have h₃ := isSemisimpleRepresentation_of_baseChange (L := ℂ)
      (cmHarrisBettiComponentTowerRepresentation D C ρ u.index i) h₂
    exact isSemisimpleModule_fixedVectors_of_isSemisimpleRepresentation (inverseOpposite U.obj)
      (cmHarrisBettiComponentTowerRepresentation D C ρ u.index i)
      (towerAction _ _).V.isSmooth h₃
  · intro i hi
    obtain ⟨e, -⟩ := hcmp ℓ₀ lam₀ i
    have hlev := subsingleton_cmHarrisLambdaCohomology_of_topologicalKrullDim_le D C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q ρ existence
      geometry hRigid U ℓ₀ lam₀ d hd i hi
    let φ := cmHarrisLambdaTowerFixedLegIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ₀ ρ existence geometry hRigid lam₀ i
      (hadm lam₀ i).1 U
    have hfix : Subsingleton (fixedVectors (cmHarrisLambdaTowerCohomology D C preservation
        composition unitCoherence associativity comparison symmetry stability square
        universality dualityNaturality polarizationStability compatibility h htor q ℓ₀ ρ
        existence geometry hRigid lam₀ i).V.representation KU) :=
      @Equiv.subsingleton _ _ ((Action.forget _ _).mapIso φ).toLinearEquiv.symm.toEquiv hlev
    exact subsingleton_of_subsingleton_baseChange (FiniteCompletion K lam₀.1)
      e.toEquiv.subsingleton

/-- **The semisimple Hecke model from uniformization and naturality.** The semisimplicity of
the complexified Betti tower is `cmHarrisComplexBettiTowerSemisimple`. -/
theorem cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality_succ
    (hU : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid) :
    CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U :=
  cmHarrisTowerSemisimpleHeckeModel_of_inputs (U := U) (hU := hU) (hnat := hnat)
    (hss := cmHarrisComplexBettiTowerSemisimple (D := D) (C := C) (ρ := ρ))

end SuccRank

section GeneralRankAssembly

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

/-- **The semisimple Hecke model from uniformization and naturality**, for a central simple
unitary datum of any rank `n` (which is at least `2`, so `n = r + 1`). -/
theorem cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality
    (hU : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid) :
    CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by have := D.rank_gt_one; omega⟩
  exact cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality_succ
    (U := U) (hU := hU) (hnat := hnat)

/-- **The semisimple Hecke model from naturality**: the complex uniformization input is
supplied by `cmHarrisComplexUniformization`, so only the `Λ`-Betti naturality remains. -/
theorem cmHarrisTowerSemisimpleHeckeModel_of_naturality
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid) :
    CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U :=
  cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
    (cmHarrisComplexUniformization D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q) hnat

end GeneralRankAssembly

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
