import Langlands.Endoscopy.CoTempered.MixedOrderedModel
import Langlands.Endoscopy.CoTempered.MixedWhittakerRows
import Langlands.Endoscopy.TwistedGL.StandardDescent

/-! # Arthur's normalization on other realizations of the standard module -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized

open _root_.CategoryTheory GeneralLinear Langlands.Classification Whittaker
open Langlands.LocalFactor CommonClosure

universe u l

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
  {n : ℕ} {W : MixedSign.Space.{u,max u l} F E n} {act : W ≃ₗ[ℂ] W}

/-- The model of Arthur's normalization is isomorphic to the standard module of every
tempered Langlands datum whose Langlands quotient is `W`. -/
theorem nonempty_equiv_standardModule (r : ArthurNormalized.{u,l} σ hσ ψ W act) (hn : 0 < n)
    (e : (fieldData F E).TemperedLanglandsDatum.{max u l,u} n)
    (he : e.IsLanglandsQuotient W) : letI := (fieldData F E).topology
    Nonempty (r.model.representation.Equiv e.standardModule.representation) := by
  let := (fieldData F E).topology
  let d₀ : (fieldData F E).TemperedLanglandsDatum.{l,u} n :=
    ⟨r.shape,r.blocks,r.irreducible,r.tempered,r.exponents,r.decreasing⟩
  let d := d₀.universeLift.{u,l,u}
  have h₀ : d₀.standardModule = r.model :=
    NormalizedIntertwining.twistedProductInduced_eq_induced_real (fieldData F E)
      r.shape r.blocks r.exponents
  let i : r.model ≅ d.standardModule :=
    eqToIso h₀.symm ≪≫ SmoothRep.mkIso (d₀.universeLiftStandardModuleEquiv.{u,l,u})
  have hd : d.IsLanglandsQuotient W := IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso i)
    ⟨r.standard.2.2.1.1,r.proj,r.standard.2.1⟩
  obtain ⟨a,ha,hb⟩ := glRegularLanglandsDataUniqueness.{u,l} p (E.asPadicField (p := p))
    (fieldData F E) n hn d e W W hd he ⟨Iso.refl W⟩
  obtain ⟨k⟩ := d.nonempty_standardModule_iso_of_matching e a ha hb
  exact ⟨SmoothRep.equivOfIso (i ≪≫ k)⟩

/-- Arthur's action is carried to every realization `Z` of the standard module through every
quotient map: the conjugate of the model's twist is a twisted automorphism of `Z` fixing a
nonzero Whittaker functional, and it lifts the action of `W` through `q` and `φ`. -/
theorem exists_lift (r : ArthurNormalized.{u,l} σ hσ ψ W act)
    {Z J : MixedSign.Space.{u,max u l} F E n}
    (Ψ : letI := (fieldData F E).topology; r.model.representation.Equiv Z.representation)
    (q : letI := (fieldData F E).topology; Z.representation.IntertwiningMap J.representation)
    (φ : letI := (fieldData F E).topology; J.representation.Equiv W.representation) :
    letI := (fieldData F E).topology
    ∃ a : Z ≃ₗ[ℂ] Z,
      (∀ g x, a (Z.representation g x) = Z.representation (glTwist σ n hσ g) (a x)) ∧
      (∃ Ω : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
        Z.representation, Ω ≠ 0 ∧ ∀ x, Ω.val (a x) = Ω.val x) ∧
      ∀ x, φ (q (a x)) = act (φ (q x)) := by
  let := (fieldData F E).topology
  let M := r.model.representation
  refine ⟨Ψ.symm.toLinearEquiv.trans (r.op.op.trans Ψ.toLinearEquiv), ?_, ?_, ?_⟩
  · intro g x
    change Ψ (r.op.op (Ψ.symm (Z.representation g x))) =
      Z.representation (glTwist σ n hσ g) (Ψ (r.op.op (Ψ.symm x)))
    exact (congrArg (fun z => Ψ (r.op.op z)) (Ψ.symm.toIntertwiningMap.isIntertwining _ _ g x)).trans
      ((congrArg Ψ (r.op.intertwine _ _)).trans (Ψ.toIntertwiningMap.isIntertwining _ _ _ _))
  · refine ⟨functionalsComap Ψ.symm.toIntertwiningMap r.functional, ?_, ?_⟩
    · intro h
      apply r.op.nonzero
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      have hy := congrArg (fun ℓ => (Subtype.val ℓ : Module.Dual ℂ Z) (Ψ y)) h
      change r.functional.val (Ψ.symm (Ψ y)) = 0 at hy
      rw [Ψ.symm_apply_apply] at hy
      exact hy
    · intro x
      change r.functional.val (Ψ.symm (Ψ (r.op.op (Ψ.symm x)))) = r.functional.val (Ψ.symm x)
      rw [Ψ.symm_apply_apply]
      exact r.op.normalized _
  · intro x
    have h := r.descends (φ.toIntertwiningMap.comp (q.comp Ψ.toIntertwiningMap)) (Ψ.symm x)
    change φ (q (Ψ (r.op.op (Ψ.symm x)))) = act (φ (q (Ψ (Ψ.symm x)))) at h
    rw [Ψ.apply_symm_apply] at h
    exact h

/-- If an automorphism `A` of a realization `Y` of `W` is Arthur's descent for every
Whittaker-normalized twist of a module `I` isomorphic to the model, then `A` is Arthur's
action of `W` carried along the isomorphism `κ : Y ≅ W`. -/
theorem eq_of_isArthurDescent (r : ArthurNormalized.{u,l} σ hσ ψ W act)
    {V Z : Type (max u l)} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {I : Representation ℂ (GeneralLinear n E.field) V}
    {Y : Representation ℂ (GeneralLinear n E.field) Z}
    (Θ : letI := (fieldData F E).topology; I.Equiv r.model.representation)
    (κ : letI := (fieldData F E).topology; Y.Equiv W.representation) (A : Z ≃ₗ[ℂ] Z)
    (hA : letI := (fieldData F E).topology;
      ∀ (Ω : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n) I)
      (T : WhittakerTwist (glTwist σ n hσ) I Ω), TwistedGL.IsArthurDescent Y T A) :
    ∀ y, κ (A y) = act (κ y) := by
  let := (fieldData F E).topology
  let Ω := functionalsComap Θ.toIntertwiningMap r.functional
  let T : WhittakerTwist (glTwist σ n hσ) I Ω :=
    { op := Θ.toLinearEquiv.trans (r.op.op.trans Θ.symm.toLinearEquiv)
      nonzero := by
        intro h
        apply r.op.nonzero
        apply Subtype.ext
        apply LinearMap.ext
        intro y
        have hy := congrArg (fun ℓ => (Subtype.val ℓ : Module.Dual ℂ V) (Θ.symm y)) h
        change r.functional.val (Θ (Θ.symm y)) = 0 at hy
        rw [Θ.apply_symm_apply] at hy
        exact hy
      intertwine := by
        intro g v
        change Θ.symm (r.op.op (Θ (I g v))) = I (glTwist σ n hσ g) (Θ.symm (r.op.op (Θ v)))
        exact (congrArg (fun z => Θ.symm (r.op.op z)) (Θ.toIntertwiningMap.isIntertwining _ _ g v)).trans
          ((congrArg Θ.symm (r.op.intertwine _ _)).trans
            (Θ.symm.toIntertwiningMap.isIntertwining _ _ _ _))
      normalized := by
        intro v
        change r.functional.val (Θ (Θ.symm (r.op.op (Θ v)))) = r.functional.val (Θ v)
        rw [Θ.apply_symm_apply]
        exact r.op.normalized _ }
  obtain ⟨-, -, hd⟩ := hA Ω T
  intro y
  obtain ⟨m, hm⟩ := r.standard.2.1 (κ y)
  let s : I.IntertwiningMap Y :=
    κ.symm.toIntertwiningMap.comp (r.proj.comp Θ.toIntertwiningMap)
  have hs : s (Θ.symm m) = y := by
    change κ.symm (r.proj (Θ (Θ.symm m))) = y
    rw [Θ.apply_symm_apply, hm, κ.symm_apply_apply]
  have h := hd s (Θ.symm m)
  rw [hs] at h
  rw [h]
  change κ (κ.symm (r.proj (Θ (Θ.symm (r.op.op (Θ (Θ.symm m))))))) = act (κ y)
  rw [Θ.apply_symm_apply, Θ.apply_symm_apply, κ.apply_symm_apply, ← r.induces, hm]

end Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized
