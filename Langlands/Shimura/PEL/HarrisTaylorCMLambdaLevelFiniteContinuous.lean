import Langlands.Shimura.PEL.HarrisTaylorCMLambdaCohomology
import Langlands.Shimura.PEL.HarrisCoefficientPrimeValuation
import Langlands.Cohomology.HarrisCMCohomology.Statement
import Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGenerationStatement
import Langlands.Cohomology.DivisibleSystem.EtaleAdicReductionKernel
import Langlands.Cohomology.DivisibleSystem.HarrisLatticeLimit
import Langlands.Shimura.BaseChangeContinuousOrbits

/-! # Finite dimensionality and continuity of the `λ`-adic cohomology of a CM level

For a small CM level `U`, the `λ`-adic cohomology `H^d(S_U ×_F F̄, W)_λ` is the extension of
scalars `K_λ ⊗ lim_r H^d(X̄_U, W_r)` of the `ℓ`-power torsion limit. This module shows that it is
finite-dimensional over `K_λ` and that `Gal(F̄/F)` acts on it with continuous orbits, assuming
finiteness of the torsion-stage cohomology of `X̄_U` (`HarrisCMCohomologyFiniteStatement`),
smoothness of the Galois action on it (`HarrisCMGaloisCohomologySmoothStatement`) and the finite
generation and Mittag-Leffler exactness of `ℓ`-adic étale cohomology
(`EtaleAdicFiniteGenerationStatement`) on `X̄_U`. See `HarrisTaylorCMLambdaLevelFiniteContinuous.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Filter Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Langlands.Shimura
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Cohomology
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.ContinuousGaloisAction (HasContinuousOrbits)

/-! ## Limits of actions -/

section ActionLimit

variable {R : Type} [CommRing R] {Γ : Type} [Monoid Γ] {J : Type} [SmallCategory J]

/-- The module of a limit of `Γ`-actions on `R`-modules is the limit of the underlying modules,
through an identification `N` of the underlying diagram with a diagram `F` of modules. -/
def actionLimitVIso (G : J ⥤ Action (ModuleCat.{0} R) Γ) (F : J ⥤ ModuleCat.{0} R)
    (N : G ⋙ Action.forget (ModuleCat.{0} R) Γ ≅ F) : (limit G).V ≅ limit F :=
  preservesLimitIso (Action.forget (ModuleCat.{0} R) Γ) G ≪≫ HasLimit.isoOfNatIso N

/-- `actionLimitVIso` is compatible with the limit projections. -/
@[reassoc]
theorem actionLimitVIso_hom_π (G : J ⥤ Action (ModuleCat.{0} R) Γ) (F : J ⥤ ModuleCat.{0} R)
    (N : G ⋙ Action.forget (ModuleCat.{0} R) Γ ≅ F) (j : J) :
    (actionLimitVIso G F N).hom ≫ limit.π F j = (limit.π G j).hom ≫ N.hom.app j := by
  simp only [actionLimitVIso, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π]
  rw [← Category.assoc, preservesLimitIso_hom_π]
  rfl

end ActionLimit

/-! ## Uniform smallness of `ℓ ^ r` in `K_λ` -/

section Smallness

variable (p : Global.FinitePlace ℚ) {K : Type} [Field K] [NumberField K]

/-- The coefficient prime is a nonzero natural number. -/
instance harrisCoefficientPrime_neZero : NeZero (harrisCoefficientPrime p) :=
  ⟨harrisCoefficientPrime_ne_zero p⟩

/-- The coefficient ring `∏_{λ | p} O_λ` is `ℓ`-adically complete. -/
instance isAdicComplete_harrisCoefficientPrime :
    IsAdicComplete (Ideal.span {((harrisCoefficientPrime p : ℕ) : HarrisCoefficientIntegers K p)})
      (HarrisCoefficientIntegers K p) :=
  DivisibleSystem.isAdicComplete_harrisCoefficientIntegers (harrisCoefficientPrime p) K
    (harrisCoefficientPrime_mem p)

/-- In `K_λ`, viewed as an algebra over `∏_{λ' | p} O_{λ'}` through the `λ`-component, the
elements `ℓ ^ r c` tend to zero as `r → ∞`, uniformly in `c`. -/
theorem tendsto_harrisCoefficientComponent_pow_mul (l : FinitePlacesAbove K p) :
    letI := harrisCoefficientComponentAlgebra K p l
    Tendsto (fun x : ℕ × HarrisCoefficientIntegers K p =>
      algebraMap (HarrisCoefficientIntegers K p) (FiniteCompletion K l.1)
        (((harrisCoefficientPrime p : ℕ) : HarrisCoefficientIntegers K p) ^ x.1 * x.2))
      (atTop ×ˢ ⊤) (𝓝 0) := by
  let _ := harrisCoefficientComponentAlgebra K p l
  intro N hN
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hN
  have hball : {x : FiniteCompletion K l.1 | Valued.v.restrict x < γ.1} ∈
      𝓝 (0 : FiniteCompletion K l.1) :=
    Valued.mem_nhds_zero.mpr ⟨γ, le_rfl⟩
  have hpow := Valued.tendsto_zero_pow_of_v_lt_one (harrisCoefficientPrime_valued_lt_one p l)
    hball
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hpow Filter.univ_mem) ?_
  rintro ⟨r, c⟩ ⟨hr, -⟩
  apply hγ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
  have hc : Valued.v.restrict (algebraMap (HarrisCoefficientIntegers K p)
      (FiniteCompletion K l.1) c) ≤ 1 :=
    (Valuation.restrict_le_one_iff _).mpr (c l).2
  rw [map_mul, map_pow, map_natCast, Valuation.map_mul]
  calc _ ≤ Valued.v.restrict (((harrisCoefficientPrime p : ℕ) : FiniteCompletion K l.1) ^ r) * 1 :=
        mul_le_mul' le_rfl hc
    _ < γ.1 := by rwa [mul_one]

end Smallness

/-! ## The `ℓ`-power torsion limit at a CM level -/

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable [HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

variable (l : FinitePlacesAbove K p) (degree : ℕ)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

local notation "ellR" => ((harrisCoefficientPrime p : ℕ) : HarrisCoefficientIntegers K p)

local notation "Xbar" => Functor.obj (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q) U

local notation "Tdiv" => cmHarrisGeometricCoefficientDivisibleSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p (harrisCoefficientPrime p)
  (harrisCoefficientPrime_ne_zero p) existence geometry hRigid

local notation "cohAct" => cmHarrisGeometricGaloisCohomologyAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p (harrisCoefficientPrime p)
  (harrisCoefficientPrime_ne_zero p) existence geometry hRigid

local notation "ellAdic" => cmHarrisEllAdicCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
  hRigid degree

local notation "ellπ" => cmHarrisAdicCohomologyπ D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p (harrisCoefficientPrime p)
  (harrisCoefficientPrime_ne_zero p) existence geometry hRigid degree

local notation "lambdaCoh" => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
  hRigid l degree

local notation "hAFGstmt" => DivisibleSystem.EtaleAdicFiniteGenerationStatement Xbar Rcoeff
  (harrisCoefficientPrime p)

local notation "hFinStmt" => HarrisCMCohomology.HarrisCMCohomologyFiniteStatement D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p
  (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry hRigid

local notation "hSmoothStmt" => HarrisCMCohomology.HarrisCMGaloisCohomologySmoothStatement D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p
  (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry hRigid

/-- The Galois actions on the `ℓ`-power torsion stages have, as underlying diagram of modules,
the étale cohomology of the geometric coefficient tower of `X̄_U`. -/
def cmHarrisEllForgetIso :
    cohAct degree ⋙ Action.forget (ModuleCat.{0} Rcoeff)
        (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≅
      (Tdiv).tower ⋙ EtaleDerivedSections.cohomology Xbar Rcoeff degree :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Functor.comp_map, Action.forget_map, Iso.refl_hom]
    exact cmHarrisGeometricGaloisCohomologyAction_map_hom D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p _ _ existence
      geometry hRigid degree f

/-- The `ℓ`-power torsion limit `lim_r H^d(X̄_U, W_r)`, a limit of Galois actions, has as module
the `ℓ`-adic étale cohomology of the geometric coefficient system of `X̄_U`. -/
def cmHarrisEllAdicVIso :
    (ellAdic).V ≅
      (EtaleAdicCohomology.adicCohomology Xbar Rcoeff degree).obj (Tdiv).tower :=
  actionLimitVIso (cohAct degree) _
    (cmHarrisEllForgetIso D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U ρ p existence geometry hRigid degree)

/-- The identification `cmHarrisEllAdicVIso` is compatible with the projections to the torsion
stages. -/
theorem cmHarrisEllAdicVIso_π_apply (r : ℕ) (x : (ellAdic).V) :
    (EtaleAdicCohomology.adicCohomologyπ degree (Tdiv).tower r).hom
        ((cmHarrisEllAdicVIso D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U ρ p existence geometry hRigid
          degree).hom.hom x) =
      (ellπ (op r)).hom.hom x := by
  have h1 := actionLimitVIso_hom_π (cohAct degree) _
    (cmHarrisEllForgetIso D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U ρ p existence geometry hRigid degree) (op r)
  exact congrArg (fun φ => φ.hom x) h1

/-- Under the `ℓ`-adic finite generation statement on `X̄_U` and finiteness of its torsion-stage
cohomology, the `ℓ`-power torsion limit `lim_r H^d(X̄_U, W_r)` is a finite module over
`∏_{λ | p} O_λ`. -/
theorem cmHarrisEllAdicCohomology_finite (hAFG : hAFGstmt) (hfin : hFinStmt) :
    Module.Finite Rcoeff (ellAdic).V := by
  have hH := ((hAFG (Tdiv) fun m q' => hfin q' (op m)).1 degree).2
  exact Module.Finite.equiv (cmHarrisEllAdicVIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid
    degree).toLinearEquiv.symm

/-- Under the same statements, a class of `lim_r H^d(X̄_U, W_r)` vanishing in the stage `r` is
`ℓ ^ r` times a class. -/
theorem cmHarrisEllAdic_exists_eq_pow_smul (hAFG : hAFGstmt) (hfin : hFinStmt) {r : ℕ}
    (x : (ellAdic).V) (hx : (ellπ (op r)).hom.hom x = 0) :
    ∃ y : (ellAdic).V, x = ellR ^ r • y := by
  let e := cmHarrisEllAdicVIso D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q U ρ p existence geometry hRigid degree
  have hSE := (hAFG (Tdiv) fun m q' => hfin q' (op m)).2 r degree
  obtain ⟨y, hy⟩ := DivisibleSystem.exists_eq_pow_smul_of_adicCohomologyπ_eq_zero (Tdiv) hSE
    (e.hom.hom x) ((cmHarrisEllAdicVIso_π_apply D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid degree r
      x).trans hx)
  refine ⟨e.inv.hom y, ?_⟩
  have hx' : x = e.inv.hom (e.hom.hom x) := by
    rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]
  rw [hx', hy, map_smul]

/-- Under the statements above and smoothness of the Galois action on the torsion stages, every
class of `lim_r H^d(X̄_U, W_r)` is moved by an open subgroup of `Gal(F̄/F)` only within its class
modulo `ℓ ^ r`. -/
theorem cmHarrisEllAdic_exists_openSubgroup (hAFG : hAFGstmt) (hfin : hFinStmt)
    (hsm : hSmoothStmt) (x : (ellAdic).V) (r : ℕ) :
    ∃ H : OpenSubgroup (Field.absoluteGaloisGroup F), ∀ g ∈ H, ∃ y : (ellAdic).V,
      ((ellAdic).ρ g).asHom.hom x - x = ellR ^ r • y := by
  obtain ⟨H, hH⟩ := hsm degree (op r) ((ellπ (op r)).hom.hom x)
  refine ⟨H, fun g hg => cmHarrisEllAdic_exists_eq_pow_smul D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
    hRigid degree hAFG hfin _ ?_⟩
  have hcomm := congrArg (fun φ => φ.hom x) ((ellπ (op r)).comm g)
  have hfix := (Representation.mem_invariants _ _).mp hH ⟨g, hg⟩
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [map_sub, hcomm]
  exact sub_eq_zero.mpr hfix

/-! ## Finite dimensionality and continuity of the `λ`-adic cohomology -/

/-- Under the `ℓ`-adic finite generation statement on `X̄_U` and finiteness of its torsion-stage
cohomology, `H^d(S_U ×_F F̄, W)_λ` is finite-dimensional over `K_λ`. -/
theorem cmHarrisLambdaCohomologyFiniteDimensional_of_statements (hAFG : hAFGstmt)
    (hfin : hFinStmt) :
    CMHarrisLambdaCohomologyFiniteDimensional D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid l degree := by
  let _ := harrisCoefficientComponentAlgebra K p l
  have := cmHarrisEllAdicCohomology_finite D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid degree hAFG hfin
  exact Module.Finite.base_change Rcoeff (FiniteCompletion K l.1) (ellAdic).V

/-- Under the statements above and smoothness of the Galois action on the torsion stages of
`X̄_U`, the action of `Gal(F̄/F)` on `H^d(S_U ×_F F̄, W)_λ` has continuous orbits for the module
topology over `K_λ`. -/
theorem cmHarrisLambdaCohomologyContinuous_of_statements (hAFG : hAFGstmt) (hfin : hFinStmt)
    (hsm : hSmoothStmt) :
    CMHarrisLambdaCohomologyContinuous D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid l degree := by
  let _ := harrisCoefficientComponentAlgebra K p l
  have := cmHarrisEllAdicCohomology_finite D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid degree hAFG hfin
  exact LatticeGaloisRepresentation.hasContinuousOrbits_baseChangeAction
    (L := FiniteCompletion K l.1) (ellAdic) ellR (tendsto_harrisCoefficientComponent_pow_mul p l)
    (cmHarrisEllAdic_exists_openSubgroup D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid degree hAFG
      hfin hsm)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
