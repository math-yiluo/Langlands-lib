import Langlands.AlgebraicGeometry.FirstOrderLiftsRelativeDimension
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionCriteria

/-! # First-order deformations of the Harris CM moduli problem

The tangent fibres of the Harris CM moduli presheaf at a point over a field `κ`, and the
statement that they are `Hom_κ(W, -)` for an `(n - 1)`-dimensional `W`, naturally in the
coefficients. See `HarrisTaylorCMTangentDimensionStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry.FirstOrderLifts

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

local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality

/-- The first-order test base `Spec (κ ⊕ κᵏ)` over `F`, the spectrum of the trivial square-zero
extension of a field `κ` by `κᵏ`, with structure morphism through `Spec κ`. -/
def firstOrderTest (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F)) (k : ℕ) : DisBases :=
  test (TrivSqZeroExt κ (Fin k → κ)) (Spec.map (constMap κ k) ≫ β)

/-- The closed point `Spec κ ⟶ Spec (κ ⊕ κᵏ)` of a first-order test base, given by the
projection `κ ⊕ κᵏ → κ`. -/
def firstOrderTestPoint (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F)) (k : ℕ) :
    test κ β ⟶ firstOrderTest D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality κ β k :=
  ObjectProperty.homMk (Over.homMk (Spec.map (fstMap κ k)) (by
    change Spec.map (fstMap κ k) ≫ Spec.map (constMap κ k) ≫ β = β
    rw [← Spec.map_comp_assoc, constMap_fstMap, Spec.map_id, Category.id_comp]))

/-- The morphism `Spec (κ ⊕ κˡ) ⟶ Spec (κ ⊕ κᵏ)` of first-order test bases induced by a
`κ`-linear map `h : κᵏ → κˡ`. -/
def firstOrderTestMap (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F)) {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    firstOrderTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β l ⟶
      firstOrderTest D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β k :=
  ObjectProperty.homMk (Over.homMk (Spec.map (tangentMap κ φ)) (by
    change Spec.map (tangentMap κ φ) ≫ Spec.map (constMap κ k) ≫ β =
      Spec.map (constMap κ l) ≫ β
    rw [← Spec.map_comp_assoc, constMap_tangentMap]))

omit [IsCMField F] [IsScalarTower ℚ F A] in
theorem firstOrderTestPoint_comp_firstOrderTestMap (κ : Type) [Field κ]
    (β : Spec (.of κ) ⟶ Spec (.of F)) {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    firstOrderTestPoint D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β l ≫
      firstOrderTestMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β φ =
      firstOrderTestPoint D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ β k := by
  ext : 1
  apply Over.OverMorphism.ext
  change Spec.map (fstMap κ l) ≫ Spec.map (tangentMap κ φ) = Spec.map (fstMap κ k)
  rw [← Spec.map_comp, tangentMap_fstMap]

/-- The tangent fibre of the moduli presheaf at level `U` at a class `x` over `Spec κ`, with
coefficients `κᵏ`: the classes over `Spec (κ ⊕ κᵏ)` whose restriction to the closed point
is `x`. -/
def tangentFibre (U : SmallCMLevel D) (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) (k : ℕ) : Type 1 :=
  {y : ((moduli).obj U).obj (Opposite.op (firstOrderTest D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality κ β k)) //
    ((moduli).obj U).map (firstOrderTestPoint D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality κ β k).op y = x}

/-- Restriction of tangent classes along the first-order test map induced by a linear map
`h : κᵏ → κˡ`. -/
def tangentFibreMap (U : SmallCMLevel D) (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (y : tangentFibre D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor U κ β x k) :
    tangentFibre D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor U κ β x l :=
  ⟨((moduli).obj U).map (firstOrderTestMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality κ β φ).op y.1, by
    rw [← Functor.map_comp_apply, ← op_comp,
      firstOrderTestPoint_comp_firstOrderTestMap]
    exact y.2⟩

/-- **Tangent dimension at a fixed level.** For every field `κ` over `F` and every class `x`
of the moduli presheaf at level `U` over `Spec κ`, there is an `(n - 1)`-dimensional
`κ`-vector space `W` with bijections between the tangent fibres at `x` with coefficients `κᵏ`
and `Hom_κ(W, κᵏ)`, natural in all `κ`-linear maps `κᵏ → κˡ`. -/
def CMLevelTangentDimensionStatement (U : SmallCMLevel D) : Prop :=
  ∀ (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))),
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module κ W),
      Module.Finite κ W ∧ Module.finrank κ W = n - 1 ∧
      ∃ e : ∀ k : ℕ, tangentFibre D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor U κ β x k ≃ (W →ₗ[κ] (Fin k → κ)),
        ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
          (y : tangentFibre D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor U κ β x k),
          e l (tangentFibreMap D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor U κ β x φ y) = φ ∘ₗ e k y

/-- **Tangent dimension of the Harris CM moduli problem** (Harris–Taylor 2001, §III.1;
Kottwitz, JAMS 1992, §5): under the hypotheses of `CMLevelRelativeDimensionStatement`, the
tangent fibres of the moduli presheaf at every sufficiently small level are `Hom_κ(W, -)` for
an `(n - 1)`-dimensional `W`, naturally in the coefficients. -/
def CMTangentDimensionStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (U : SmallCMLevel D),
    CMLevelTangentDimensionStatement D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
