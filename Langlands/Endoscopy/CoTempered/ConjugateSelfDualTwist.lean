import Langlands.Endoscopy.CoTempered.ArthurRowInputs
import Langlands.Endoscopy.CoTempered.MixedQuadraticEquivarianceProof
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Endoscopy.LClassNormalizationProof
import Langlands.Endoscopy.ECR.ConjugateOuter
import Langlands.Representation.Induction.BinaryProduct

/-! # Pinned twist stability for sums of conjugate-self-dual parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind MixedOperators Langlands.Weil.Local Langlands.LocalFactor
open CommonClosure Correspondence BaseChange GLNormalization _root_.Matrix

universe u t l
set_option maxHeartbeats 1600000

namespace ConjugateSelfDualTwist

private theorem trace_conjugate {Γ : Type*} [Group Γ] {m : ℕ} {ρ : Γ →* ComplexGL m}
    {D : ConjugationData Γ} (h : ∃ B, IsInvariantPairing D ρ B) (z : Γ) :
    trace (ρ (D.c z)).val = trace (ρ z⁻¹).val := by
  obtain ⟨A,hA⟩ := (conjugateDualityPairing Γ D m ρ).mpr h
  symm
  rw [← trace_units_conj A, hA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv D.c, map_inv, inv_inv]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem associated_trace (lift : Option (QuadraticWeilLift F E))
    {m : ℕ} (Y : ARep nonarchimedean (weilSubgroup F E) m)
    (h : ∃ ε, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some s => s.aData) Y.val ε) (w : weilSubgroup F E) (b : SL₂) :
    trace ((associatedArtinRep Y).val ((match lift with
      | none => w
      | some s => s.action w),b)).val =
    trace ((associatedArtinRep Y).val (w⁻¹,b⁻¹)).val := by
  obtain ⟨ε,hε⟩ := h
  cases lift with
  | some s => exact trace_conjugate (s.associated_invariant Y hε) (w,b)
  | none =>
    obtain ⟨_,B,⟨hB,hi⟩,_⟩ := hε
    refine trace_conjugate (D := ConjugationData.untwisted _) (ρ := (associatedArtinRep Y).val)
      ⟨B,hB,?_⟩ (w,b)
    exact fun z => hi (z,(artinNorm F E).diagonal z.1)

private theorem dual_class {m : ℕ}
    (φ ψ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) m)
    (ht : ∀ w b, trace (ψ.val (w,b)).val = trace (φ.val (w⁻¹,b⁻¹)).val) :
    lClassOf ψ = dualLClass (lClassOf φ) := by
  let e := standaloneWeilEquiv F E
  have hs := (completeReducibility F E m).1
  have he : lClassOf (changeWeil e.symm ψ) = lClassOf (changeWeil e.symm (dualL φ)) := by
    apply StandardParameter.class_eq_of_character_eq (hs _) (hs _)
    rintro ⟨w,b⟩
    change trace (ψ.val (e.symm w,b)).val = trace ((φ.val (e.symm w,b))⁻¹).val.transpose
    rw [ht, trace_transpose, ← map_inv φ.val]
    rfl
  obtain ⟨g,hg⟩ := Quotient.exact he
  change lClassOf ψ = lClassOf (dualL φ)
  refine Quotient.sound ⟨g,?_⟩
  rintro ⟨w,b⟩
  have h : g * ψ.val (e.symm (e w),b) = (dualL φ).val (e.symm (e w),b) * g := hg (e w,b)
  rwa [e.symm_apply_apply] at h

private theorem conjugate_image (hgal : QuadraticLClassEquivarianceStatement.{u,t,l})
    (lift : Option (QuadraticWeilLift F E)) {n : ℕ} {d : Fin n → ℕ}
    (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (hY : ∀ j, ∃ ε, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some s => s.aData) (Y j).val ε)
    (pos : 0 < ∑ j, d j) (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ) (hl : σ = 1 ↔ lift = none)
    (c : FullMap.{u,t,max u l} (E.asPadicField (p := p)))
    (hfull : IsFullCorrespondence (E.asPadicField (p := p)) c)
    (φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ j, d j))
    (ht : ∀ w b, trace (φ.val (w,b)).val = ∑ j, trace ((associatedArtinRep (Y j)).val
      (standaloneWeilEquiv F E w,b)).val)
    (A B : AutomorphicObject.{u,max u l} (E.asPadicField (p := p)) ⟨_,pos⟩)
    (hA : onLClasses (E.asPadicField (p := p)) c ⟨_,pos⟩ (lClassOf φ) =
      automorphicClassOf (E.asPadicField (p := p)) A)
    (hB : onLClasses (E.asPadicField (p := p)) (artinMap (E.asPadicField (p := p)) c)
      ⟨_,pos⟩ (lClassOf φ) = automorphicClassOf (E.asPadicField (p := p)) B) :
    letI := (fieldData F E).topology
    Nonempty (Representation.Equiv (A.obj.representation.comp (entrywiseAut σ (∑ j, d j)).toMonoidHom)
      B.obj.representation) := by
  let := (fieldData F E).topology
  let K := E.asPadicField (p := p)
  let N : ℕ+ := ⟨_,pos⟩
  let ψ := match lift with
    | none => φ
    | some s => changeWeil (GeometricColumn.conjugation s) φ
  have he : lClassOf ψ = dualLClass (lClassOf φ) := by
    apply dual_class φ ψ
    intro w b
    rw [ht, map_inv]
    cases lift with
    | none =>
      change trace (φ.val (w,b)).val = _
      rw [ht]
      exact Finset.sum_congr rfl fun j _ => associated_trace none (Y j) (hY j) _ b
    | some s =>
      change trace (φ.val (GeometricColumn.conjugation s w,b)).val = _
      rw [ht, GeometricColumn.conjugation, s.standaloneWeilEquiv_conjugation]
      exact Finset.sum_congr rfl fun j _ => associated_trace (some s) (Y j) (hY j) _ b
  have hψ : onLClasses K c N (lClassOf ψ) = automorphicClassOf K B := by
    exact (congrArg (onLClasses K c N) he).trans
      ((congrArg (c N) (localWDClass_dual_eq K N (lClassOf φ))).trans hB)
  cases lift with
  | none =>
    have h1 : (entrywiseAut σ (∑ j, d j)).toMonoidHom = MonoidHom.id _ := by
      ext g : 1
      rw [hl.mpr rfl]
      exact entrywiseAut_one_apply g
    rw [h1]
    exact (automorphicClassOf_eq_iff K A B).mp (hA.symm.trans hψ)
  | some s =>
    exact hgal s σ (fun eq => Option.some_ne_none _ (hl.mp eq)) hσ hc c hfull N φ A B hA hψ

end ConjugateSelfDualTwist

open ConjugateSelfDualTwist in
/-- Pinned twist stability follows from quadratic equivariance of the full GL correspondence. -/
theorem conjugateSelfDualTwist_of_quadratic (hgal : QuadraticLClassEquivarianceStatement.{u,t,l}) :
    ConjugateSelfDualTwistStatement.{u,t,l} := by
  intro p hp F E lift _base n d Y hY pos σ hσ hc hl c hfull rep hrep
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let K := E.asPadicField (p := p)
  let N : ℕ+ := ⟨_,pos⟩
  obtain ⟨φ,ht,R,hR,⟨eR⟩⟩ := hrep
  let D := localWDClass.{u,t} K N (lClassOf φ)
  have hd := artin_smoothDual K hfull.2.1 N (parameterDual K D)
  unfold artinMap at hd
  rw [parameterDual_involutive] at hd
  obtain ⟨B,A,hB,hA,⟨eD⟩⟩ := hd
  obtain ⟨eσ⟩ := conjugate_image hgal lift Y hY pos σ hσ hc hl c hfull φ ht A B hA.symm hB.symm
  obtain ⟨eBR⟩ := (automorphicClassOf_eq_iff K B R).mp (hB.trans hR)
  let e := eBR.trans eR
  let f := ECR.SymmetricBlocks.pinnedDualEquiv σ hσ B.obj.representation pos B.property.2 B.property.1
  let a := (f.trans (BinaryTensor.compEquiv eD (entrywiseAut σ N).toMonoidHom)).trans eσ
  let S := (e.symm.trans a.symm).trans (BinaryTensor.compEquiv e (glTwist σ N hσ).toMonoidHom)
  exact ⟨S.toLinearEquiv, fun g v => S.toIntertwiningMap.isIntertwining _ _ g v⟩

/-- The representation attached to a sum of conjugate-self-dual parameters
is isomorphic to its pullback by the pinned twist. -/
theorem conjugateSelfDualTwist : ConjugateSelfDualTwistStatement.{u,t,l} :=
  conjugateSelfDualTwist_of_quadratic quadraticLClassEquivariance

end Langlands.Endoscopy.CoTempered
