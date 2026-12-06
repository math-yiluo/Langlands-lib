import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof
import Langlands.Shimura.Coefficients.AlgebraicTopology
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteness
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Finiteness of the Harris relative cohomology -/

noncomputable section

open Algebra NumberField Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "K∞" => D.archimedeanCentralizer C

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Admissibility of the Hilbert action implies admissibility of its finite vectors. -/
theorem isAdmissibleGKModule_compactAction (P : RealRepresentation.{u,v,w,h} D C) :
    IsAdmissibleGKModule P.compactAction := by
  intro d τ hτ
  let S := gkIntertwiners P.compactAction d τ
  let T := intertwiners P.action K∞ d τ
  let j := P.finitePart.toSubmodule.subtype
  let J : S →ₗ[ℂ] T :=
    ((LinearMap.llcomp ℂ _ _ _ j).comp S.subtype).codRestrict T (fun f => by
      intro k x
      exact congrArg Subtype.val (f.property k x))
  let : FiniteDimensional ℂ T := P.admissible d τ hτ
  refine Module.Finite.of_injective J ?_
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Subtype.val_injective (congrArg (fun t : T => t.val x) h)

private theorem continuous_archimedeanAdjoint_coefficient
    (x : D.complexLieAlgebra) (l : Module.Dual ℂ D.complexLieAlgebra) :
    Continuous fun k : K∞ => l ((D.archimedeanPair C).ad k x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    exact continuous_add.comp (hx.prodMk hy)
  | tmul z X =>
    let B := ℝ ⊗[ℚ] A
    let : Module.Finite ℚ A := D.finite_rat
    let : TopologicalSpace B := moduleTopology ℝ B
    let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
    letI : LieRing B := LieRing.ofAssociativeRing
    let S : Submodule ℝ B := D.realLieAlgebra.toSubmodule
    let f : S →ₗ[ℝ] ℂ :=
      (l.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ D.realLieAlgebra z)
    obtain ⟨f', hf'⟩ := f.exists_extend
    have hf'cont : Continuous f' := IsModuleTopology.continuous_of_linearMap f'
    have hunit : Continuous fun k : K∞ => (k.val.1.1 : Bˣ) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hconj : Continuous fun k : K∞ =>
        ((k.val.1.1 : Bˣ) : B) * (X : B) * ((k.val.1.1⁻¹ : Bˣ) : B) :=
      ((Units.continuous_val.comp hunit).mul continuous_const).mul
        (Units.continuous_coe_inv.comp hunit)
    have h (k : K∞) :
        l ((D.archimedeanPair C).ad k (z ⊗ₜ[ℝ] X)) =
          f' (((k.val.1.1 : Bˣ) : B) * (X : B) * ((k.val.1.1⁻¹ : Bˣ) : B)) := by
      change l (D.complexAdjoint k.val (z ⊗ₜ[ℝ] X)) = _
      rw [D.complexAdjoint_tmul]
      exact (LinearMap.congr_fun hf' (D.realAdjoint k.val X : S)).symm
    simp_rw [h]
    exact hf'cont.comp hconj

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem continuous_coefficientKRepresentation_coefficient
    (x : ℂ ⊗[L] W) (l : Module.Dual ℂ (ℂ ⊗[L] W)) :
    Continuous fun k : K∞ => l (D.coefficientKRepresentation C ρ k x) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : TopologicalSpace (ℂ ⊗[L] W) := moduleTopology ℂ _
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hchange : Continuous (AlgebraInvolution.pointsMap σ j) :=
    AlgebraInvolution.continuous_pointsMap σ j Complex.continuous_ofReal
  have htower : Continuous (AlgebraInvolution.towerPoints σ L ℂ) :=
    AlgebraInvolution.continuous_towerPoints σ L ℂ
  change Continuous fun k : K∞ =>
    l (ρ.act ℂ (AlgebraInvolution.towerPoints σ L ℂ (AlgebraInvolution.pointsMap σ j k.val)) x)
  exact (IsModuleTopology.continuous_of_linearMap l).comp
    ((ρ.continuous_act x).comp (htower.comp (hchange.comp continuous_subtype_val)))

/-- The `K_∞`-equivariant alternating cochains are finite-dimensional for an
admissible real representation and finite-dimensional algebraic coefficients. -/
theorem finiteDimensional_equivariantCochains [FiniteDimensional L W]
    (P : RealRepresentation.{u,v,w,h} D C) (q : ℕ) :
    Module.Finite ℂ ((D.archimedeanPair C).equivariantCochains
      (P.compactAction.tprod (D.coefficientKRepresentation C ρ)) q) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LieRing (ℝ ⊗[ℚ] A) := LieRing.ofAssociativeRing
  let S : Submodule ℝ (ℝ ⊗[ℚ] A) := D.realLieAlgebra.toSubmodule
  let : FiniteDimensional ℝ D.realLieAlgebra :=
    inferInstanceAs (FiniteDimensional ℝ S)
  exact HarishChandraPair.finiteDimensional_equivariantTensorCochains
    (D.archimedeanPair C) P.compactAction (D.coefficientKRepresentation C ρ)
    (isAdmissibleGKModule_compactAction D C P)
    (continuous_archimedeanAdjoint_coefficient D C)
    (continuous_coefficientKRepresentation_coefficient D C ρ)
    q

/-- The relative cohomology in every degree is finite-dimensional for an admissible
real representation and finite-dimensional algebraic coefficients. -/
def HarrisKottwitzCohomologyFinitenessStatement : Prop :=
  ∀ [FiniteDimensional L W] (P : RealRepresentation.{u,v,w,h} D C) (q : ℕ),
    FiniteDimensional ℂ (relativeCohomology D C ρ P q)

theorem finiteDimensional_relativeCohomology :
    HarrisKottwitzCohomologyFinitenessStatement.{u,v,w,a,h} D C ρ := by
  intro _ P q
  let : Module.Finite ℚ A := D.finite_rat
  letI : LieRing (ℝ ⊗[ℚ] A) := LieRing.ofAssociativeRing
  let S : Submodule ℝ (ℝ ⊗[ℚ] A) := D.realLieAlgebra.toSubmodule
  let : FiniteDimensional ℝ D.realLieAlgebra :=
    inferInstanceAs (FiniteDimensional ℝ S)
  exact HarishChandraPair.finiteDimensional_tensorCohomology
    (D.archimedeanPair C) P.compactAction (D.coefficientKRepresentation C ρ)
    (isAdmissibleGKModule_compactAction D C P)
    (continuous_archimedeanAdjoint_coefficient D C)
    (continuous_coefficientKRepresentation_coefficient D C ρ)
    P.lie (D.coefficientLie ρ) q

end Langlands.Shimura.KottwitzReal
