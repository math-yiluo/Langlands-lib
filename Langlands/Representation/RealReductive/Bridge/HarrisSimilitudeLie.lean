import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Shimura.PEL.HarrisNormOneTemperedScalarTwist

/-!
# Lie algebras and exponentials of the Harris similitude group

The Lie algebra of the real reductive realization is the graph of the
infinitesimal multiplier over the Harris real Lie algebra. The graph map
respects the bracket, and its extension of scalars identifies the two
complex Lie algebras. The graph map identifies the adjoint actions, group
exponentials, and derivatives of curves through the identity.
-/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator
open Langlands.LinearLieGroup Langlands.Shimura

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "R" => harrisSimilitude D C
local notation "𝔤R" => RealReductiveGroup.lieAlgebra (harrisSimilitude D C)
local notation "𝔤RC" => RealReductiveGroup.complexLieAlgebra (harrisSimilitude D C)

/-- The first coordinate of the generic Lie algebra determines the infinitesimal multiplier. -/
def harrisSimilitudeRealLieEquiv :
    letI : Module.Finite ℚ A := D.finite_rat
    D.realLieAlgebra ≃ₗ⁅ℝ⁆ 𝔤R := by
  let : Module.Finite ℚ A := D.finite_rat
  let dν := AlgebraInvolution.lieMultiplier τ D.injective_algebraMap_real
  have hgraph {Y : SimilitudeAmbient A} :
      Y ∈ 𝔤R ↔
        SimilitudeAmbient.fst Y + τ (SimilitudeAmbient.fst Y) =
          algebraMap ℝ B (SimilitudeAmbient.snd Y) :=
    mem_similitudeReal_lieAlgebra_iff D.rationalInvolution (D.realPositiveKottwitzHom C)
  refine
    { toFun := fun X => ⟨((X : B), dν X), hgraph.mpr
        (AlgebraInvolution.add_apply_eq_lieMultiplier τ D.injective_algebraMap_real X)⟩
      invFun := fun Y => ⟨SimilitudeAmbient.fst Y.val, ⟨SimilitudeAmbient.snd Y.val,
        hgraph.mp Y.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun Y => Subtype.ext (SimilitudeAmbient.ext rfl
        (AlgebraInvolution.lieMultiplier_eq τ D.injective_algebraMap_real _
          (hgraph.mp Y.property)))
      map_add' := fun X Y => Subtype.ext (SimilitudeAmbient.ext rfl (map_add dν X Y))
      map_smul' := fun r X => Subtype.ext (SimilitudeAmbient.ext rfl (map_smul dν r X))
      map_lie' := ?_ }
  intro X Y
  refine Subtype.ext (SimilitudeAmbient.ext rfl ?_)
  change dν ⁅X, Y⁆ = dν X * dν Y - dν Y * dν X
  rw [show dν ⁅X, Y⁆ = 0 from AlgebraInvolution.lieMultiplier_lie τ
    D.injective_algebraMap_real X Y, mul_comm (dν X), sub_self]

/-- The complex Lie equivalence obtained by extending the graph map to `ℂ`. -/
def harrisSimilitudeComplexLieEquiv :
    letI : Module.Finite ℚ A := D.finite_rat
    D.complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔤RC := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := harrisSimilitudeRealLieEquiv D C
  refine { e.toLinearEquiv.baseChange ℝ ℂ D.realLieAlgebra 𝔤R with map_lie' := ?_ }
  intro x y
  change e.toLinearEquiv.toLinearMap.baseChange ℂ ⁅x, y⁆ =
    ⁅e.toLinearEquiv.toLinearMap.baseChange ℂ x, e.toLinearEquiv.toLinearMap.baseChange ℂ y⁆
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    erw [add_lie]
    rw [map_add, h₁, h₂, map_add, add_lie]
  | tmul z X =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      erw [lie_add (show D.complexLieAlgebra from z ⊗ₜ[ℝ] X) y₁ y₂]
      rw [map_add, h₁, h₂, map_add, lie_add]
    | tmul t Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
        LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]

@[simp]
theorem harrisSimilitudeComplexLieEquiv_tmul (z : ℂ) (X : D.realLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    harrisSimilitudeComplexLieEquiv D C (z ⊗ₜ[ℝ] X) =
      z ⊗ₜ[ℝ] harrisSimilitudeRealLieEquiv D C X :=
  rfl

/-- The real graph map intertwines conjugation by every similitude. -/
theorem harrisSimilitudeRealLieEquiv_realAdjoint (g : D.rationalInvolution.Points ℝ)
    (X : D.realLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    harrisSimilitudeRealLieEquiv D C (D.realAdjoint g X) =
      RealReductiveGroup.adjoint R g (harrisSimilitudeRealLieEquiv D C X) := by
  let : Module.Finite ℚ A := D.finite_rat
  apply (harrisSimilitudeRealLieEquiv D C).symm.injective
  change (harrisSimilitudeRealLieEquiv D C).symm
    (harrisSimilitudeRealLieEquiv D C (D.realAdjoint g X)) =
    (harrisSimilitudeRealLieEquiv D C).symm
      (RealReductiveGroup.adjoint R g (harrisSimilitudeRealLieEquiv D C X))
  rw [LieEquiv.symm_apply_apply]
  apply Subtype.ext
  change ((D.realAdjoint g X : D.realLieAlgebra) : B) =
    SimilitudeAmbient.fst (RealReductiveGroup.adjoint R g (harrisSimilitudeRealLieEquiv D C X)).val
  rw [RealReductiveGroup.coe_adjoint_apply]
  rfl

/-- The complex graph map intertwines the complexified adjoint actions. -/
theorem harrisSimilitudeComplexLieEquiv_complexAdjoint (g : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    harrisSimilitudeComplexLieEquiv D C (D.complexAdjoint g x) =
      RealReductiveGroup.complexAdjoint R g (harrisSimilitudeComplexLieEquiv D C x) := by
  let : Module.Finite ℚ A := D.finite_rat
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z X =>
    rw [D.complexAdjoint_tmul, harrisSimilitudeComplexLieEquiv_tmul,
      harrisSimilitudeComplexLieEquiv_tmul, RealReductiveGroup.complexAdjoint_tmul,
      harrisSimilitudeRealLieEquiv_realAdjoint]

/-- Weak derivatives of the algebra coordinate and the similitude equation
give the derivative in the ambient real algebra. -/
theorem harrisSimilitude_hasDerivAt_toUnits {γ : ℝ → D.rationalInvolution.Points ℝ}
    (h₀ : γ 0 = 1) (X : D.realLieAlgebra)
    (hγ : ∀ ℓ : B →ₗ[ℝ] ℝ, HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ X) 0) :
    letI : Module.Finite ℚ A := D.finite_rat
    letI := moduleNormedRing (SimilitudeAmbient A)
    letI := moduleNormedAlgebra (SimilitudeAmbient A)
    HasDerivAt (fun t => ((RealReductiveGroup.toUnits R (γ t) : (SimilitudeAmbient A)ˣ) :
      SimilitudeAmbient A)) (harrisSimilitudeRealLieEquiv D C X).val 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  let e : SimilitudeAmbient A ≃ₗ[ℝ] ((Fin (Module.finrank ℝ B) → ℝ) × ℝ) :=
    D.realCoordinates.prodCongr (LinearEquiv.refl ℝ ℝ)
  let F (t : ℝ) : SimilitudeAmbient A := RealReductiveGroup.toUnits R (γ t)
  let Y : SimilitudeAmbient A := (harrisSimilitudeRealLieEquiv D C X).val
  have hfst : HasDerivAt (fun t => D.realCoordinates (γ t).realElement)
      (D.realCoordinates (X : B)) 0 := by
    rw [hasDerivAt_pi]
    exact fun i => hγ ((LinearMap.proj i).comp D.realCoordinates.toLinearMap)
  have hsnd := KottwitzReal.hasDerivAt_multiplier_of_realElement D h₀ X hγ
  have h : HasDerivAt (fun t => e (F t)) (e Y) 0 := hfst.prodMk hsnd
  have h' := e.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => e.symm (e (F t))) (e.symm (e Y)) 0 at h'
  simpa only [LinearEquiv.symm_apply_apply] using h'

/-- The two exponentials give the same real point under the Lie algebra comparison. -/
theorem harrisSimilitude_exp_eq_pointsExp (X : D.realLieAlgebra) :
    letI : Module.Finite ℚ A := D.finite_rat
    RealReductiveGroup.exp R (harrisSimilitudeRealLieEquiv D C X) = D.pointsExp C X := by
  let : Module.Finite ℚ A := D.finite_rat
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  let Rg := R
  let g := Rg.exp (harrisSimilitudeRealLieEquiv D C X)
  let h := D.pointsExp C X
  let e := D.realMatrixEquiv C
  let p := e.toAlgHom.comp (SimilitudeAmbient.fst : SimilitudeAmbient A →ₐ[ℝ] B)
  have hp : Continuous p := p.toLinearMap.continuous_of_finiteDimensional
  have hr : (harrisSimilitudeRealLieEquiv D C X).val ∈
      Metric.eball (0 : SimilitudeAmbient A)
        (NormedSpace.expSeries ℝ (SimilitudeAmbient A)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have h₁ : (g.val.1 : B) = h.val.1 := by
    apply e.injective
    change p ((Rg.toUnits g : (SimilitudeAmbient A)ˣ) : SimilitudeAmbient A) =
      e (D.realExp C X)
    rw [Rg.coe_toUnits_exp, NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) p hp _ hr,
      D.realMatrixEquiv_realExp]
    rfl
  have hg := (AlgebraInvolution.mem_similitudes_iff τ g.val).mp g.property
  have hh := (AlgebraInvolution.mem_similitudes_iff τ h.val).mp h.property
  apply Subtype.ext
  refine Prod.ext (Units.ext h₁) (Units.ext (D.injective_algebraMap_real ?_))
  exact hg.symm.trans ((congrArg (fun x : B => x * τ x) h₁).trans hh)

end Langlands.RealReductive.Bridge
