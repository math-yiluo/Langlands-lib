import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Analysis.OperatorTraceProof
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Equivalence of the Hilbert realizations for Harris real traces -/

noncomputable section

open NumberField Algebra MeasureTheory
open Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals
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
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealRepresentation

variable {P Q R : RealRepresentation.{u,v,w,h} D C}

theorem IsEquivalent.refl (P : RealRepresentation.{u,v,w,h} D C) :
    P.IsEquivalent P :=
  ⟨ContinuousLinearEquiv.refl ℂ P.Space, fun _ _ => rfl⟩

theorem IsEquivalent.symm (hPQ : P.IsEquivalent Q) : Q.IsEquivalent P := by
  obtain ⟨e, he⟩ := hPQ
  exact ⟨e.symm, fun g x => e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩

theorem IsEquivalent.trans (hPQ : P.IsEquivalent Q) (hQR : Q.IsEquivalent R) :
    P.IsEquivalent R := by
  obtain ⟨e, he⟩ := hPQ
  obtain ⟨f, hf⟩ := hQR
  exact ⟨e.trans f, fun g x => (congrArg f (he g x)).trans (hf g (e x))⟩

/-- The norm-one restriction of a topologically irreducible representation
with central character is topologically irreducible. -/
theorem isTopologicallyIrreducible_normOne
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ) :
    IsTopologicallyIrreducible (P.action.comp (normOne σ).subtype) := by
  refine ⟨P.irreducible.1, fun U hU hstable => P.irreducible.2 U hU ?_⟩
  intro g x hx
  let z := scalarCentral σ (scale σ g)
  let a := normalized σ g
  have ha : P.action a.val x ∈ U := hstable a x hx
  rw [← scalarPoint_mul_normalized σ g, map_mul]
  change P.action z.val (P.action a.val x) ∈ U
  rw [show P.action z.val (P.action a.val x) = (χ z : ℂ) • P.action a.val x from hχ z _]
  exact U.smul_mem _ ha

/-- For two realizations with the same central character, a bounded
intertwiner on the norm-one group intertwines the full real actions. -/
theorem isEquivalent_iff_on_normOne
    {χ : Subgroup.center G →* ℂˣ} (hP : HasCentralCharacter σ P.linearAction χ)
    (hQ : HasCentralCharacter σ Q.linearAction χ) :
    P.IsEquivalent Q ↔
      ∃ e : P.Space ≃L[ℂ] Q.Space, ∀ (g : G₁) x, e (P.action g.val x) = Q.action g.val (e x) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun g => he g.val⟩
  · rintro ⟨e, he⟩
    refine ⟨e, fun g x => ?_⟩
    let z := scalarCentral σ (scale σ g)
    let a := normalized σ g
    rw [← scalarPoint_mul_normalized σ g, map_mul, map_mul]
    change e (P.action z.val (P.action a.val x)) = Q.action z.val (Q.action a.val (e x))
    rw [show P.action z.val (P.action a.val x) = (χ z : ℂ) • P.action a.val x from hP z _,
      show Q.action z.val (Q.action a.val (e x)) = (χ z : ℂ) • Q.action a.val (e x) from hQ z _,
      map_smul, he]

/-- Equivalent Hilbert realizations have the same scalar action on the full real centre. -/
theorem IsEquivalent.hasCentralCharacter_iff (hPQ : P.IsEquivalent Q)
    (χ : Subgroup.center G →* ℂˣ) :
    HasCentralCharacter σ P.linearAction χ ↔ HasCentralCharacter σ Q.linearAction χ := by
  have forward (U V : RealRepresentation.{u,v,w,h} D C) (hUV : U.IsEquivalent V)
      (hc : HasCentralCharacter σ U.linearAction χ) : HasCentralCharacter σ V.linearAction χ := by
    obtain ⟨e, he⟩ := hUV
    intro z x
    obtain ⟨y, rfl⟩ := e.surjective x
    change V.action z.val (e y) = (χ z : ℂ) • e y
    rw [← he, show U.action z.val y = (χ z : ℂ) • y from hc z y, map_smul]
  exact ⟨forward P Q hPQ, forward Q P hPQ.symm⟩

private def compactIntertwiningMap (e : P.Space ≃L[ℂ] Q.Space)
    (he : ∀ g x, e (P.action g x) = Q.action g (e x)) :
    Representation.IntertwiningMap (P.linearAction.comp (Subgroup.subtype K))
      (Q.linearAction.comp (Subgroup.subtype K)) where
  toLinearMap := e.toLinearEquiv.toLinearMap
  isIntertwining' k := LinearMap.ext (he k.val)

private def finitePartEquiv (e : P.Space ≃L[ℂ] Q.Space)
    (he : ∀ g x, e (P.action g x) = Q.action g (e x)) :
    P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule :=
  { (Langlands.FiniteVectors.map (compactIntertwiningMap e he)).toLinearMap with
    invFun := fun x => Langlands.FiniteVectors.map
      (compactIntertwiningMap e.symm (fun g y =>
        e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply]))) x
    left_inv := fun x => Subtype.ext (show e.symm (e x.val) = x.val from e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (show e (e.symm x.val) = x.val from e.apply_symm_apply _) }

private theorem finitePartEquiv_lie (e : P.Space ≃L[ℂ] Q.Space)
    (he : ∀ g x, e (P.action g x) = Q.action g (e x))
    (X : 𝔤) (x : P.finitePart.toSubmodule) :
    finitePartEquiv e he (P.lie X x) = Q.lie X (finitePartEquiv e he x) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hP := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (P.differentiates X x)
    have hQ := Q.differentiates X (finitePartEquiv e he x)
    have hpq :
        (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space))) =
          fun t => Q.action (D.pointsExp C (t • X)) (e x) :=
      funext fun _ => he _ _
    change HasDerivAt (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space)))
      (e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)) 0 at hP
    change HasDerivAt (fun t : ℝ => Q.action (D.pointsExp C (t • X)) (e x))
      (Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquiv e he x) : Q.Space) 0 at hQ
    rw [hpq] at hP
    have h0 : finitePartEquiv e he (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquiv e he x) := Subtype.ext (hP.unique hQ)
    simpa only [hc, map_smul, LinearMap.smul_apply] using
      congrArg (fun y : Q.finitePart.toSubmodule => c • y) h0
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The scalar infinitesimal character condition is independent of the Hilbert
realization. The Lie actions on finite vectors are the differentiated actions. -/
theorem IsEquivalent.hasDualInfinitesimalCharacter_iff (hPQ : P.IsEquivalent Q) :
    HasDualInfinitesimalCharacter D C ρ P ↔ HasDualInfinitesimalCharacter D C ρ Q := by
  have forward (U V : RealRepresentation.{u,v,w,h} D C) (hUV : U.IsEquivalent V)
      (h : HasDualInfinitesimalCharacter D C ρ U) : HasDualInfinitesimalCharacter D C ρ V := by
    obtain ⟨e, he⟩ := hUV
    let b := finitePartEquiv e he
    let conj := b.conjAlgEquiv ℂ
    have hLift :
        conj.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ U.lie) =
          UniversalEnvelopingAlgebra.lift ℂ V.lie := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      change conj (UniversalEnvelopingAlgebra.lift ℂ U.lie (UniversalEnvelopingAlgebra.ι ℂ X)) =
        UniversalEnvelopingAlgebra.lift ℂ V.lie (UniversalEnvelopingAlgebra.ι ℂ X)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := b.surjective y
      change b (U.lie X (b.symm (b x))) = V.lie X (b x)
      rw [b.symm_apply_apply]
      exact finitePartEquiv_lie e he X x
    intro z
    obtain ⟨c, hc, hU⟩ := h z
    refine ⟨c, hc, ?_⟩
    rw [← hLift]
    change conj (UniversalEnvelopingAlgebra.lift ℂ U.lie z) = c • 1
    rw [hU, map_smul, map_one]
  exact ⟨forward P Q hPQ, forward Q P hPQ.symm⟩

/-- The trace predicate is invariant under bounded equivalence, by rectangular
trace cyclicity and naturality of the vectorwise integral. -/
theorem IsEquivalent.hasTrace_iff (hPQ : P.IsEquivalent Q)
    (μ : Measure G₁) (f : G → ℂ) (z : ℂ) :
    P.HasTrace μ f z ↔ Q.HasTrace μ f z := by
  have forward (U V : RealRepresentation.{u,v,w,h} D C) (hUV : U.IsEquivalent V)
      (h : U.HasTrace μ f z) : V.HasTrace μ f z := by
    obtain ⟨e, he⟩ := hUV
    obtain ⟨T, hT, hz, hx⟩ := h
    let B := e.toContinuousLinearMap
    let C' := e.symm.toContinuousLinearMap
    have hBC : C'.comp B = ContinuousLinearMap.id ℂ U.Space :=
      ContinuousLinearMap.ext e.symm_apply_apply
    obtain ⟨hclass, _, hcyc⟩ := operatorTraceCyclicity U.Space V.Space T B C' hT
    refine ⟨(B.comp T).comp C', hclass, ?_, ?_⟩
    · simpa only [hBC, ContinuousLinearMap.comp_id, hz] using hcyc
    · intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      have hfun (g : G₁) : B (f g.val • U.action g.val x) = f g.val • V.action g.val (e x) := by
        rw [map_smul]
        exact congrArg (fun v : V.Space => f g.val • v) (he g.val x)
      refine ⟨(B.integrable_comp (hx x).1).congr (Filter.Eventually.of_forall hfun), ?_⟩
      change e (T (e.symm (e x))) = _
      rw [e.symm_apply_apply, (hx x).2]
      change B (∫ g : G₁, f g.val • U.action g.val x ∂μ) = _
      simpa only [hfun] using (B.integral_comp_comm (hx x).1).symm
  exact ⟨forward P Q hPQ, forward Q P hPQ.symm⟩

end RealRepresentation

end Langlands.Shimura.KottwitzReal
