import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence

/-! # Bounded intertwiners of Harris real Hilbert representations -/

noncomputable section

open NumberField Algebra MeasureTheory
open Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h j

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealRepresentation

section Intertwiner

variable {P : RealRepresentation.{u,v,w,h} D C} {Q : RealRepresentation.{u,v,w,j} D C}
  (e : P.Space ≃L[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x))

include he

private theorem inverse_intertwines (g : G) (y : Q.Space) :
    e.symm (Q.action g y) = P.action g (e.symm y) :=
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

private def compactIntertwiningMap :
    Representation.IntertwiningMap (P.linearAction.comp (Subgroup.subtype K))
      (Q.linearAction.comp (Subgroup.subtype K)) where
  toLinearMap := e.toLinearEquiv.toLinearMap
  isIntertwining' k := LinearMap.ext (he k.val)

/-- A bounded intertwining equivalence restricts to the actual compact-finite vectors,
including between realizations in different Hilbert-space universes. -/
def finitePartEquivOfIntertwiner :
    P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule :=
  { (Langlands.FiniteVectors.map (compactIntertwiningMap e he)).toLinearMap with
    invFun := fun x => Langlands.FiniteVectors.map
      (compactIntertwiningMap e.symm (inverse_intertwines e he)) x
    left_inv := fun x => Subtype.ext (show e.symm (e x.val) = x.val from e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (show e (e.symm x.val) = x.val from e.apply_symm_apply _) }

/-- Restriction of the real intertwiner preserves the compact group action. -/
theorem finitePartEquivOfIntertwiner_compactAction (k : K) (x : P.finitePart.toSubmodule) :
    finitePartEquivOfIntertwiner e he (P.compactAction k x) = Q.compactAction k (finitePartEquivOfIntertwiner e he x) :=
  Subtype.ext (he k.val x.val)

/-- Differentiation of the real intertwiner preserves the complex Lie algebra action. -/
theorem finitePartEquivOfIntertwiner_lie (X : 𝔤) (x : P.finitePart.toSubmodule) :
    finitePartEquivOfIntertwiner e he (P.lie X x) = Q.lie X (finitePartEquivOfIntertwiner e he x) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hP := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (P.differentiates X x)
    have hQ := Q.differentiates X (finitePartEquivOfIntertwiner e he x)
    have hpq :
        (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space))) =
          fun t => Q.action (D.pointsExp C (t • X)) (e x) :=
      funext fun _ => he _ _
    change HasDerivAt (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space)))
      (e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)) 0 at hP
    change HasDerivAt (fun t : ℝ => Q.action (D.pointsExp C (t • X)) (e x))
      (Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquivOfIntertwiner e he x) : Q.Space) 0 at hQ
    rw [hpq] at hP
    have h0 : finitePartEquivOfIntertwiner e he (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquivOfIntertwiner e he x) := Subtype.ext (hP.unique hQ)
    simpa only [hc, map_smul, LinearMap.smul_apply] using
      congrArg (fun y : Q.finitePart.toSubmodule => c • y) h0
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

private theorem hasCentralCharacter_of_intertwiner {χ : Subgroup.center G →* ℂˣ}
    (hc : HasCentralCharacter σ P.linearAction χ) :
    HasCentralCharacter σ Q.linearAction χ := by
  intro z x
  obtain ⟨y, rfl⟩ := e.surjective x
  change Q.action z.val (e y) = (χ z : ℂ) • e y
  rw [← he, show P.action z.val y = (χ z : ℂ) • y from hc z y, map_smul]

/-- Bounded intertwiners preserve the scalar action of the full real centre. -/
theorem hasCentralCharacter_iff_of_intertwiner {χ : Subgroup.center G →* ℂˣ} :
    HasCentralCharacter σ P.linearAction χ ↔ HasCentralCharacter σ Q.linearAction χ :=
  ⟨hasCentralCharacter_of_intertwiner e he,
    hasCentralCharacter_of_intertwiner e.symm (inverse_intertwines e he)⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem hasDualInfinitesimalCharacter_of_intertwiner
    (h : HasDualInfinitesimalCharacter D C ρ P) : HasDualInfinitesimalCharacter D C ρ Q := by
  let b := finitePartEquivOfIntertwiner e he
  let conj := b.conjAlgEquiv ℂ
  have hLift :
      conj.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ P.lie) =
        UniversalEnvelopingAlgebra.lift ℂ Q.lie := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change conj (UniversalEnvelopingAlgebra.lift ℂ P.lie (UniversalEnvelopingAlgebra.ι ℂ X)) =
      UniversalEnvelopingAlgebra.lift ℂ Q.lie (UniversalEnvelopingAlgebra.ι ℂ X)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    change b (P.lie X (b.symm (b x))) = Q.lie X (b x)
    rw [b.symm_apply_apply]
    exact finitePartEquivOfIntertwiner_lie e he X x
  intro z
  obtain ⟨c, hc, hP⟩ := h z
  refine ⟨c, hc, ?_⟩
  rw [← hLift]
  change conj (UniversalEnvelopingAlgebra.lift ℂ P.lie z) = c • 1
  rw [hP, map_smul, map_one]

/-- The scalar infinitesimal character condition is preserved by bounded intertwiners. -/
theorem hasDualInfinitesimalCharacter_iff_of_intertwiner :
    HasDualInfinitesimalCharacter D C ρ P ↔ HasDualInfinitesimalCharacter D C ρ Q :=
  ⟨hasDualInfinitesimalCharacter_of_intertwiner e he ρ,
    hasDualInfinitesimalCharacter_of_intertwiner e.symm (inverse_intertwines e he) ρ⟩

private theorem hasTrace_of_intertwiner {μ : Measure G₁} {test : G → ℂ} {z : ℂ}
    (h : P.HasTrace μ test z) : Q.HasTrace μ test z := by
  obtain ⟨T, hT, hz, hx⟩ := h
  let B := e.toContinuousLinearMap
  let C' := e.symm.toContinuousLinearMap
  have hBC : C'.comp B = ContinuousLinearMap.id ℂ P.Space :=
    ContinuousLinearMap.ext e.symm_apply_apply
  obtain ⟨hclass, _, hcyc⟩ := operatorTraceCyclicity P.Space Q.Space T B C' hT
  refine ⟨(B.comp T).comp C', hclass, ?_, ?_⟩
  · simpa only [hBC, ContinuousLinearMap.comp_id, hz] using hcyc
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hfun (g : G₁) : B (test g.val • P.action g.val x) = test g.val • Q.action g.val (e x) := by
      rw [map_smul]
      exact congrArg (fun v : Q.Space => test g.val • v) (he g.val x)
    refine ⟨(B.integrable_comp (hx x).1).congr (Filter.Eventually.of_forall hfun), ?_⟩
    change e (T (e.symm (e x))) = _
    rw [e.symm_apply_apply, (hx x).2]
    change B (∫ g : G₁, test g.val • P.action g.val x ∂μ) = _
    simpa only [hfun] using (B.integral_comp_comm (hx x).1).symm

/-- Bounded intertwiners preserve trace class and the value of the integrated trace. -/
theorem hasTrace_iff_of_intertwiner {μ : Measure G₁} {f : G → ℂ} {z : ℂ} :
    P.HasTrace μ f z ↔ Q.HasTrace μ f z :=
  ⟨hasTrace_of_intertwiner e he, hasTrace_of_intertwiner e.symm (inverse_intertwines e he)⟩

end Intertwiner

/-- An isometric intertwiner preserves unitarity on the norm-one group. -/
theorem isUnitaryOnNormOne_of_isometricIntertwiner
    {P : RealRepresentation.{u,v,w,h} D C} {Q : RealRepresentation.{u,v,w,j} D C}
    (e : P.Space ≃ₗᵢ[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x))
    (h : P.IsUnitaryOnNormOne) : Q.IsUnitaryOnNormOne := by
  intro g u v
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  simpa only [e.inner_map_map, ← he g.val x, ← he g.val y] using h g x y

end RealRepresentation

end Langlands.Shimura.KottwitzReal
