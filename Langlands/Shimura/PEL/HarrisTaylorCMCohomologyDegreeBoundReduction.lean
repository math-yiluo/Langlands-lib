import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs
import Langlands.Shimura.PEL.HarrisTaylorCMLevelDimensionStatement
import Langlands.Geometry.EtaleCohomologicalDimensionStatement
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The range of degrees of the Harris CM cohomology from two geometric inputs

The vanishing `H^i(S_U ×_F F̄, W)_λ = 0` for `i > 2(n - 1)` follows from the bound
`cd(X) ≤ 2 dim X` on the étale cohomology of a scheme of finite type over a separably closed
field, applied to the torsion stages, and from the relative dimension `n - 1` of the level
schemes over `F`. See `HarrisTaylorCMCohomologyDegreeBoundReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Cohomology
open Langlands.AlgebraicGeometry

/-! ## Two algebraic lemmas -/

/-- A limit of actions on modules whose underlying modules are all subsingletons has a
subsingleton underlying module. -/
theorem subsingleton_limit_action_V {R : Type} [Ring R] {Γ : Type} [Monoid Γ]
    {J : Type} [SmallCategory J] (G : J ⥤ Action (ModuleCat.{0} R) Γ) [HasLimit G]
    (hG : ∀ j, Subsingleton (G.obj j).V) : Subsingleton (limit G).V := by
  have h1 : 𝟙 (limit G) = 0 := by
    apply limit.hom_ext
    intro j
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  have h0 : ∀ x : (limit G).V, x = 0 := by
    intro x
    have hx := congrArg (fun f : limit G ⟶ limit G => f.hom.hom x) h1
    simpa only [Action.id_hom, ModuleCat.id_apply, Action.zero_hom,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hx
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- A tensor product with a subsingleton right factor is a subsingleton. -/
theorem subsingleton_tensorProduct_of_right {R M N : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (hN : Subsingleton N) :
    Subsingleton (M ⊗[R] N) := by
  have h0 : ∀ x : M ⊗[R] N, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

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

/-! ## The geometric level over `F̄` -/

section Geometric

variable (U : SmallCMLevel D)

local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

/-- The structure morphism of the geometric level `X̄_U = S_U ×_F F̄` is the base change of the
structure morphism of the chosen representing scheme. -/
theorem cmGeometricOverTower_obj_hom :
    ((geometricOver).obj U).hom =
      pullback.snd ((chosen) U).base.obj.hom (cmGeometricFieldMap (F := F)) :=
  rfl

/-- The geometric level is quasi-compact over `F̄`: the representing scheme is H-projective,
hence proper, over `F`. -/
instance cmGeometricOverTower_quasiCompact : QuasiCompact ((geometricOver).obj U).hom := by
  have : IsProper ((chosen) U).base.obj.hom := ((chosen) U).projective.isProper
  rw [cmGeometricOverTower_obj_hom]
  infer_instance

/-- The geometric level is locally of finite type over `F̄`. -/
instance cmGeometricOverTower_locallyOfFiniteType :
    LocallyOfFiniteType ((geometricOver).obj U).hom := by
  infer_instance

/-- Given the relative dimension of the level schemes, the geometric level is smooth of
relative dimension `n - 1` over `F̄`. -/
theorem cmGeometricOverTower_smoothOfRelativeDimension
    (hdim : CMLevelRelativeDimensionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    SmoothOfRelativeDimension (n - 1) ((geometricOver).obj U).hom := by
  have := hdim hdiv hn U ((chosen) U)
  rw [cmGeometricOverTower_obj_hom]
  infer_instance

/-- Given the relative dimension of the level schemes, the geometric level `X̄_U` has
dimension at most `n - 1`. -/
theorem topologicalKrullDim_cmGeometricSchemeTower_le
    (hdim : CMLevelRelativeDimensionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    topologicalKrullDim ((cmGeometricSchemeTower D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q).obj U) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have := cmGeometricOverTower_smoothOfRelativeDimension D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U hdim hdiv hn
  exact topologicalKrullDim_le_of_smoothOfRelativeDimension ((geometricOver).obj U).hom (n - 1)

end Geometric

/-! ## The reduction -/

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

/-- **Range of degrees from two geometric inputs.** The bound `cd(X) ≤ 2 dim X` for schemes
of finite type over a separably closed field (SGA 4, Exp. X, Cor. 4.3; Milne, *Étale
cohomology*, VI, Thm. 1.1), together with the relative dimension `n - 1` of the level schemes
(Harris–Taylor 2001, §III.1), gives `H^i(S_U ×_F F̄, W)_λ = 0` for every `i > 2(n - 1)`. -/
theorem cmHarrisKottwitzCohomologyDegreeBound_of_inputs
    (hcd : EtaleDerivedSections.TorsionCohomologicalDimensionStatement.{0})
    (hdim : CMLevelRelativeDimensionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor) :
    CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn ℓ _ _ lam i hi
  have hX := topologicalKrullDim_cmGeometricSchemeTower_le D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U hdim hdiv hn
  have hstage : ∀ r : ℕᵒᵖ,
      Subsingleton ((cmHarrisGeometricGaloisCohomologyAction D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
        (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry
        (hRigid U) i).obj r).V := by
    intro r
    exact hcd (AlgebraicClosure F) _
      ((cmGeometricOverTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q).obj U).hom (n - 1) hX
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

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
