import Langlands.Endoscopy.CoTempered.TraceGamma
import Langlands.Endoscopy.CoTempered.DiagramNormalizationProof
import Langlands.Endoscopy.Parameter.TemperedProduct
import Langlands.LocalFactor.Inductive.SystemInductionCorrectionProof

/-! # Conjugation over the trace character by induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Matrix Filter _root_.Topology Parameter Parameter.LocalKind GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart Langlands.Endoscopy.LocalFactor VirtualRepresentation

universe u g

/-- Left translation absorbs an inner conjugation of the inducing action. -/
private def translateInduction {G H : Type u} [Group G] [Group H]
    (S : Subgroup G) [S.FiniteIndex] (i : S ≃* H) (c : H ≃* H) (x : G)
    (hx : ∀ a : S, x * a.val = (i.symm (c (i a))).val * x)
    (A : FiniteRepresentation.{0,u,u} ℂ H) :
    FiniteRepresentation.Equiv
      (FiniteRepresentation.induce S (FiniteRepresentation.restrict i.toMonoidHom A))
      (FiniteRepresentation.induce S (FiniteRepresentation.restrict i.toMonoidHom
        (FiniteRepresentation.restrict c.toMonoidHom A))) := by
  let t := i.trans (c.trans i.symm)
  have hx' (a : S) : x⁻¹ * a.val = (t.symm a).val * x⁻¹ := by
    have h : x * (t.symm a).val = (t (t.symm a)).val * x := hx _
    rw [t.apply_symm_apply] at h
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  let B := FiniteRepresentation.restrict i.toMonoidHom A
  let C := FiniteRepresentation.restrict i.toMonoidHom (FiniteRepresentation.restrict c.toMonoidHom A)
  let e : Representation.coindV S.subtype B.representation ≃ₗ[ℂ]
      Representation.coindV S.subtype C.representation :=
    { toFun := fun f => ⟨fun y => f.val (x * y), by
        intro a y
        change f.val (x * (a.val * y)) = A.representation (c (i a)) (f.val (x * y))
        rw [← mul_assoc, hx, mul_assoc]
        have h := f.property (i.symm (c (i a))) (x * y)
        change _ = A.representation (i (i.symm (c (i a)))) (f.val (x * y)) at h
        rwa [i.apply_symm_apply] at h⟩
      invFun := fun f => ⟨fun y => f.val (x⁻¹ * y), by
        intro a y
        change f.val (x⁻¹ * (a.val * y)) = A.representation (i a) (f.val (x⁻¹ * y))
        rw [← mul_assoc, hx', mul_assoc]
        have h := f.property (t.symm a) (x⁻¹ * y)
        change _ = A.representation (c (i (i.symm (c.symm (i a))))) (f.val (x⁻¹ * y)) at h
        rwa [i.apply_symm_apply, c.apply_symm_apply] at h⟩
      left_inv := by intro f; apply Subtype.ext; funext y; exact congrArg f.val (mul_inv_cancel_left x y)
      right_inv := by intro f; apply Subtype.ext; funext y; exact congrArg f.val (inv_mul_cancel_left x y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine Representation.Equiv.mk e ?_
  intro y
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext a
  exact congrArg f.val (mul_assoc x a y)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {n : ℕ} (s : QuadraticWeilLift F E)

private theorem induce_conjugate (A B : Pair.{u,u} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (f : WeilDeligneRepresentation.Equiv B (conjugatePair F E s.action s.norm_action A)) :
    induce F (baseExtension F) E bot_le (underlyingClass F E A hA) =
    induce F (baseExtension F) E bot_le (underlyingClass F E B hB) := by
  let K := baseExtension F
  let S := (weilSubgroup F E).subgroupOf (weilSubgroup F K)
  let i := (nestedWeilEquiv F K E bot_le).toMulEquiv
  let x : weilSubgroup F K := ⟨s.w⁻¹, by rw [show weilSubgroup F K = ⊤ from baseWeil_eq_top F]; trivial⟩
  have hx (a : S) : x * a.val = (i.symm (s.action (i a))).val * x := by
    apply Subtype.ext
    change s.w⁻¹ * (i a).val = (s.action (i a)).val * s.w⁻¹
    rw [s.action_val, mul_inv_cancel_right]
  unfold underlyingClass
  rw [induce_ofRepresentation F K E bot_le ⟨A.toFiniteRepresentation, hA⟩,
    induce_ofRepresentation F K E bot_le ⟨B.toFiniteRepresentation, hB⟩]
  apply ExactGrothendieckGroup.ofRepresentation_eq_of_equiv
  exact (translateInduction S i s.action x hx A.toFiniteRepresentation).trans
    (FiniteRepresentation.induceEquiv S
      (FiniteRepresentation.restrictEquiv i.toMonoidHom f.representationEquiv.symm))

variable {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)
  (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ))

include μ in
private theorem trace_epsilon (A B : Pair.{u,u} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (f : WeilDeligneRepresentation.Equiv B (conjugatePair F E s.action s.norm_action A))
    (z : ℂ) :
    let t := normalizedSystem.{u,u} F
    let ψE := traceCharacter F (baseExtension F) E bot_le ψ
    conditionalDeligneValue F t.val.1 t.val.2 t.property E ψE ν.val (underlyingClass F E A hA) z =
    conditionalDeligneValue F t.val.1 t.val.2 t.property E ψE ν.val (underlyingClass F E B hB) z := by
  intro t ψE
  have h (x : Virtual.{u,u} F E) := extensionLambda.induce_value F t.val.1 t.val.2 t.property
    (baseExtension F) E bot_le ψ μ ν (Inductive.systemInductionCorrection F) x z
  have hd : degree F E (underlyingClass F E A hA) = degree F E (underlyingClass F E B hB) := by
    unfold underlyingClass
    rw [ExactGrothendieckGroup.degree_ofRepresentation, ExactGrothendieckGroup.degree_ofRepresentation]
    exact congrArg Nat.cast (FiniteRepresentation.rank_eq_of_equiv f.representationEquiv).symm
  have he := h (underlyingClass F E A hA)
  rw [induce_conjugate s A B hA hB f, h, hd] at he
  have he' := (mul_left_cancel he).symm
  rw [conditionalLanglandsValue_eq, conditionalLanglandsValue_eq] at he'
  exact he'

include μ in
/-- For the trace character and self-dual measures, conjugation on the Weil
variable preserves the modified gamma function at every spectral parameter. -/
theorem trace_gamma (φ φ' : LRep nonarchimedean (weilSubgroup F E) n)
    (h : ∀ w d, φ'.val (w,d) = φ.val (s.action w,d)) :
    let ψE := traceCharacter F (baseExtension F) E bot_le ψ
    normalizedGamma.{u,u} F E φ ψE ν.val = normalizedGamma.{u,u} F E φ' ψE ν.val := by
  intro ψE
  have e := artinConjugateEquiv.{u,u} F E s.action s.norm_action φ φ' h
  funext z
  rw [normalizedGamma_factor, normalizedGamma_factor,
    monodromyFactor_conjugate F E s.action s.norm_action φ φ' h,
    trace_epsilon s μ ν _ _ (artinFactorPair_continuous F E φ)
      (artinFactorPair_continuous F E φ') e z]

private theorem mixed_trace (X : StarFactors.{u}) (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    (Y : LRep nonarchimedean (weilSubgroup X.F X.E) X.n)
    (hY : IsConjugateSelfDual ((weilAction X.lift).prodTrivial SL₂) Y.val) :
    mixedFactor X.gl Y X.ψE X.μ = normalizedGamma.{u,u} X.F X.E
      (tensorL (associatedArtinRep X.conjugateGL) Y) X.ψE X.μ := by
  let U := tensorL (associatedArtinRep X.gl) (dualL Y)
  let V := tensorL (associatedArtinRep X.conjugateGL) Y
  obtain ⟨J,hJ⟩ := hY
  let Z := match X.lift with
    | none => U
    | some t => t.conjugateL U
  have h : normalizedGamma.{u,u} X.F X.E U X.ψE X.μ =
      normalizedGamma.{u,u} X.F X.E Z X.ψE X.μ := by
    unfold Z
    cases X.lift with
    | none => rfl
    | some t => exact trace_gamma t μ X.measureE U (t.conjugateL U) (fun _ _ => rfl)
  refine h.trans (Eq.symm ?_)
  apply normalizedGamma_congr X.F X.E V Z _ _ (tensorGL (1,J))
  rintro ⟨w,d⟩
  have hz : Z.val (w,d) = U.val ((weilAction X.lift).c w,d) := by
    unfold Z
    cases X.lift <;> rfl
  have hgl : (associatedArtinRep X.conjugateGL).val (w,d) =
      (associatedArtinRep X.gl).val ((weilAction X.lift).c w,d) := by
    unfold StarFactors.conjugateGL
    cases X.lift with
    | none => rfl
    | some t =>
      change X.gl.val ((t.action w,d),(artinNorm X.F X.E).diagonal w) =
        X.gl.val ((t.action w,d),(artinNorm X.F X.E).diagonal (t.action w))
      rw [t.diagonal_action]
  rw [hz]
  apply tensorGL_intertwine
  · rw [one_mul, mul_one, hgl]
  · exact Units.ext (hJ (w,d))

/-- Factor the two multipliers near zero and identify both mixed gamma functions
and their quotient using the two residual dualities. -/
theorem traceGamma : TraceGammaStatement.{u,g} := by
  intro X μ d T G _ _ _ _ Q L U D R M M₀ _ _ _ _ P P₀ w w₀ I hw hw₀ h a b common
  obtain ⟨⟨J,hJ⟩,hφ⟩ := h
  have hB : IsConjugateSelfDual ((weilAction X.lift).prodTrivial SL₂)
      (associatedArtinRep X.ψ₀).val := by
    refine ⟨J, ?_⟩
    rintro ⟨w,d⟩
    have hd : (artinNorm X.F X.E).diagonal ((weilAction X.lift).c w) =
        (artinNorm X.F X.E).diagonal w := by
      cases X.lift with
      | none => rfl
      | some t => exact t.diagonal_action w
    specialize hJ ((w,d),(artinNorm X.F X.E).diagonal w)
    change _ = (((X.ψ₀.val ((((weilAction X.lift).c w),d),
      (artinNorm X.F X.E).diagonal ((weilAction X.lift).c w)))⁻¹).val)ᵀ * J.val
    rw [hd]
    exact hJ
  have hf := (diagramNormalization μ X.measureE X.gl (associatedArtinRep X.ψ₀)
    X.φπ₀ T w w₀ I (hw.trans hw₀.symm)).2
  rw [hw,hw₀] at hf
  have hA := mixed_trace X μ (associatedArtinRep X.ψ₀) hB
  have hL := mixed_trace X μ X.φπ₀ hφ
  refine ⟨hf, ?_, hA, hL⟩
  unfold StarFactors.mixedA StarFactors.mixedL
  rw [hA,hL]
  rfl

end Langlands.Endoscopy.CoTempered.MainDiagram
