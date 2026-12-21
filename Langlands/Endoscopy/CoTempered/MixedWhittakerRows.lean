import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Representation.Whittaker.FunctionalExactness
import Langlands.Representation.RankinSelberg.UnequalRankSpecializationInputs
import Langlands.Group.GL.UpperUnipotentCompactContainmentProof

/-! # Arthur actions on the standard module and its tempered subrepresentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized
open GeneralLinear Whittaker RankinSelberg Langlands.LocalFactor CommonClosure
universe u v
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {n : ℕ} {U V W : MixedSign.Space.{u,max u v} F E n}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W}
    (a : ArthurNormalized.{u,v} σ hσ ψ W A)

/-- The inducing representation used to define the action on the quotient. -/
abbrev model := standardModule a.shape a.blocks a.exponents

/-- Arthur's standard-module action fixes every Whittaker functional for the
chosen character, since the space of functionals is a line. -/
theorem fixes_model (hn : 0 < n) : letI := (fieldData F E).topology
    ∀ ℓ : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
      a.model.representation, ∀ x, ℓ.val (a.op.op x) = ℓ.val x := by
  let := (fieldData F E).topology
  obtain ⟨Ω,_,line⟩ := TwistedGL.temperedInductionWhittaker.{u,v}
    (E.asPadicField (p := p)) ψ hn a.shape a.blocks (fun i => (a.exponents i : ℂ))
    (fun i => ⟨a.irreducible i,a.tempered i⟩)
  obtain ⟨c,hc⟩ := line a.functional
  have hne : c ≠ 0 := by
    intro hz
    exact a.op.nonzero (hc.trans (hz ▸ zero_smul ℂ Ω))
  intro ℓ x
  obtain ⟨d,hd⟩ := line ℓ
  have hval (y : a.model) : a.functional.val y = c * Ω.val y :=
    congrArg (fun f => (Subtype.val f) y) hc
  have h := a.op.normalized x
  rw [hval,hval] at h
  rw [hd]
  change d * Ω.val (a.op.op x) = d * Ω.val x
  exact congrArg (d * ·) (mul_left_cancel₀ hne h)

include a in
/-- Pull a functional back through the chosen Langlands projection. -/
theorem fixes (hn : 0 < n) : letI := (fieldData F E).topology
    ∀ ℓ : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
      W.representation, ∀ x, ℓ.val (A x) = ℓ.val x := by
  let := (fieldData F E).topology
  intro ℓ x
  obtain ⟨y,rfl⟩ := a.standard.2.1 x
  rw [a.induces]
  exact a.fixes_model hn (functionalsComap a.proj ℓ) y

/-- The same descent equation holds for every map to the quotient. -/
theorem descends : letI := (fieldData F E).topology
    ∀ q : a.model.representation.IntertwiningMap W.representation,
      ∀ y, q (a.op.op y) = A (q y) := by
  let := (fieldData F E).topology
  intro q y
  obtain ⟨c,h⟩ := a.standard.2.2.2 q
  rw [h,h,map_smul,a.induces]

private theorem extends_functional (hn : 0 < n) : letI := (fieldData F E).topology
    U.IsIrreducible → (fieldData F E).IsTempered U.representation →
    ∀ j : U.representation.IntertwiningMap V.representation, Function.Injective j →
    ∃ ℓ : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
      V.representation, functionalsComap j ℓ ≠ 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let K := E.asPadicField (p := p)
  let D := fieldData F E
  let := D.topology
  let := D.generalLinearTopologicalGroup (r+1)
  intro hu ht j hj
  rw [entrywiseCharacter_eq_standardCharacter ψ r]
  have h := analyticTemperedWhittakerType K ψ U.representation hu ht
  obtain ⟨ω,hω⟩ := h.exists_ne_zero
  obtain ⟨ℓ,hℓ⟩ := functionalsComap_surjective_of_smooth (upperUnipotent (r+1) E.field)
    (upperUnipotent_isLimitOfCompactSubgroups K D (r+1)) (standardCharacter ψ r)
    (UnequalRankAssembly.character_locallyConstant_of_whittakerType K D r
      (standardCharacter ψ r) U.representation h) j hj V.isSmooth ω
  exact ⟨ℓ,fun hz => hω (congrArg Subtype.val (hℓ.symm.trans hz))⟩

/-- On a tempered kernel the standard action restricts to Arthur's action.
Genericity and extension of functionals give a nonzero restriction. -/
theorem restricts (d : ArthurNormalized.{u,v} σ hσ ψ U S) (hn : 0 < n) :
    letI := (fieldData F E).topology
    U.IsIrreducible → (fieldData F E).IsTempered U.representation →
    (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
    ∀ (j : U.representation.IntertwiningMap a.model.representation)
      (q : a.model.representation.IntertwiningMap W.representation),
      Function.Injective j → j.toLinearMap.range = q.toLinearMap.ker →
      ∀ u, a.op.op (j u) = j (S u) := by
  let := (fieldData F E).topology
  intro hu ht hs j q hj hex u
  let := hu
  obtain ⟨ℓ,hℓ⟩ := extends_functional.{u,v} (F := F) (E := E) (ψ := ψ) (U := U) (V := a.model)
    hn hu ht j hj
  let m := functionalsComap j ℓ
  have hinj : Function.Injective (coefficientMap U.representation m) := by
    intro y z hyz
    apply (modelEquiv U.representation m (fun h => hℓ (Subtype.ext h))).toLinearEquiv.injective
    exact Subtype.ext hyz
  have hz : q (j u) = 0 := by
    change j u ∈ q.toLinearMap.ker
    rw [← hex]
    exact ⟨u,rfl⟩
  have hm : a.op.op (j u) ∈ j.toLinearMap.range := by
    rw [hex]
    change q (a.op.op (j u)) = 0
    rw [a.descends,hz,map_zero]
  obtain ⟨y,hy⟩ := hm
  change j y = a.op.op (j u) at hy
  rw [← hy]
  apply congrArg j
  apply hinj
  ext g
  obtain ⟨b,rfl⟩ := (glTwist σ n hσ).surjective g
  change ℓ.val (j (U.representation (glTwist σ n hσ b) y)) =
    m.val (U.representation (glTwist σ n hσ b) (S u))
  rw [j.isIntertwining,hy,← a.op.intertwine,a.fixes_model hn,← hs,d.fixes hn]
  change ℓ.val (a.model.representation b (j u)) = ℓ.val (j (U.representation b u))
  rw [j.isIntertwining]

end Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized
