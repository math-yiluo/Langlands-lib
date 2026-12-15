import Langlands.Endoscopy.InductionTransport
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Laws of induction and Whittaker transport -/

noncomputable section

namespace Langlands.Endoscopy.InductionTransport

open Induction Aubert.General.GroupTransport Whittaker MeasureTheory.Measure

universe u v w x y

/-- Comparison of actual subgroup modular characters, independent of all choices
of smooth characters. The second clause specializes to their positive square roots. -/
def ModulusStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P Q : Subgroup G) [LocallyCompactSpace P] [LocallyCompactSpace Q]
    (α : G ≃ₜ* G) (h : ∀ g : G, g ∈ P ↔ α g ∈ Q),
    (∀ p : P, modularCharacter (subgroupEquiv α h p) = modularCharacter p) ∧
    ∀ (χ : SmoothCharacter ℂ P) (η : SmoothCharacter ℂ Q),
      (∀ p : P, (χ.toMonoidHom p : ℂ) = (Real.sqrt (modularCharacter p : ℝ) : ℂ)) →
      (∀ q : Q, (η.toMonoidHom q : ℂ) = (Real.sqrt (modularCharacter q : ℝ) : ℂ)) →
      ∀ p : P, η.toMonoidHom (subgroupEquiv α h p) = χ.toMonoidHom p

/-- Transport on functions and the full Whittaker space, including the reversed
and composite transports. The subgroup characters need only correspond. -/
def CompositionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {P Q : Subgroup G} {α : G ≃ₜ* G} {χ : SmoothCharacter ℂ P} {η : SmoothCharacter ℂ Q}
    {σ : Representation ℂ P V} {τ : Representation ℂ Q W} (d : Change α χ η σ τ),
    (∀ (f : Sections χ σ) (g : G), (d.pullback f).1.1 g = d.value (f.1.1 (α.symm g))) ∧
    (∀ (f : Sections χ σ) (g : G), d.pullback (normalizedSmoothInduced P χ σ g f) =
      normalizedSmoothInduced Q η τ (α g) (d.pullback f)) ∧
    (d.symm.pullback.toLinearEquiv = d.pullback.toLinearEquiv.symm) ∧
    (∀ {X : Type x} [AddCommGroup X] [Module ℂ X] {R : Subgroup G} {β : G ≃ₜ* G}
      {ζ : SmoothCharacter ℂ R} {υ : Representation ℂ R X} (d' : Change β η ζ τ υ),
      (d.trans d').pullback.toLinearEquiv = d.pullback.toLinearEquiv.trans d'.pullback.toLinearEquiv) ∧
    ∀ {U U' : Subgroup G} (ψ : U →* ℂˣ) (ψ' : U' →* ℂˣ) (h : ∀ g : G, g ∈ U ↔ α g ∈ U')
      (a : ∀ n : U, ψ' (subgroupEquiv α h n) = ψ n),
    let hi : ∀ g : G, g ∈ U' ↔ α.symm g ∈ U := fun g => by simpa using (h (α.symm g)).symm
    let ai : ∀ n : U', ψ (subgroupEquiv α.symm hi n) = ψ' n := fun n => by
      have t := a ((subgroupEquiv α h).symm n)
      rw [ContinuousMulEquiv.apply_symm_apply] at t
      exact t.symm
    (∀ (ℓ : functionals U ψ (normalizedSmoothInduced P χ σ)) (f : Sections χ σ),
      (d.whittaker ψ ψ' h a ℓ).val (d.pullback f) = ℓ.val f) ∧
    (d.symm.whittaker ψ' ψ hi ai = (d.whittaker ψ ψ' h a).symm) ∧
    ∀ {X : Type x} [AddCommGroup X] [Module ℂ X] {R U'' : Subgroup G} {β : G ≃ₜ* G}
      {ζ : SmoothCharacter ℂ R} {υ : Representation ℂ R X} (d' : Change β η ζ τ υ)
      (ψ'' : U'' →* ℂˣ) (k : ∀ g : G, g ∈ U' ↔ β g ∈ U'')
      (b : ∀ n : U', ψ'' (subgroupEquiv β k n) = ψ' n),
    let hk := fun g => (h g).trans (k (α g))
    let ab := fun n => (b (subgroupEquiv α h n)).trans (a n)
    ((d.trans d').whittaker ψ ψ'' hk ab =
      (d.whittaker ψ ψ' h a).trans (d'.whittaker ψ' ψ'' k b))

/-- Naturality for a square of inducing intertwiners, and contravariant
naturality of the corresponding Whittaker functionals. -/
def NaturalityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} {W : Type w} {X : Type x} {Y : Type y}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {P Q : Subgroup G} {α : G ≃ₜ* G}
    {χ : SmoothCharacter ℂ P} {η : SmoothCharacter ℂ Q}
    {σ : Representation ℂ P V} {τ : Representation ℂ Q W}
    {σ' : Representation ℂ P X} {τ' : Representation ℂ Q Y}
    (d : Change α χ η σ τ) (d' : Change α χ η σ' τ')
    (A : σ.IntertwiningMap σ') (B : τ.IntertwiningMap τ'),
    (∀ v : V, d'.value (A v) = B (d.value v)) →
    let i := smoothInducedMap P (twistIntertwining χ.toMonoidHom A)
    let j := smoothInducedMap Q (twistIntertwining η.toMonoidHom B)
    (∀ f : Sections χ σ, d'.pullback (i f) = j (d.pullback f)) ∧
    ∀ {U U' : Subgroup G} (ψ : U →* ℂˣ) (ψ' : U' →* ℂˣ) (h : ∀ g : G, g ∈ U ↔ α g ∈ U')
      (a : ∀ n : U, ψ' (subgroupEquiv α h n) = ψ n)
      (ℓ : functionals U ψ (normalizedSmoothInduced P χ σ))
      (m : functionals U ψ (normalizedSmoothInduced P χ σ')),
      (∀ f : Sections χ σ, ℓ.val f = m.val (i f)) →
      ∀ f : Sections η τ, (d.whittaker ψ ψ' h a ℓ).val f = (d'.whittaker ψ ψ' h a m).val (j f)

/-- Left translation is untwisted. Conjugation pullback adds the indicated right
translation. Thus precomposing a functional with `L(ε)` keeps its original datum. -/
def LeftTranslationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {P Q : Subgroup G}
    {χ : SmoothCharacter ℂ P} {η : SmoothCharacter ℂ Q}
    {σ : Representation ℂ P V} {τ : Representation ℂ Q V}
    (ε : G) (h : ∀ g : G, g ∈ P ↔ ε * g * ε⁻¹ ∈ Q)
    (hc : ∀ p : P, η.toMonoidHom (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) =
      χ.toMonoidHom p)
    (ht : ∀ p : P, τ (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) = σ p),
    let L := leftTranslation (χ := χ) (η := η) (σ := σ) (τ₀ := τ) ε h hc ht
    let d := innerChange (χ := χ) (η := η) (σ := σ) (τ₀ := τ) ε h hc ht
    (∀ (f : Sections χ σ) (g : G), (L f).1.1 g = f.1.1 (ε⁻¹ * g)) ∧
    (∀ f : Sections χ σ, d.pullback f = L (normalizedSmoothInduced P χ σ ε f)) ∧
    ∀ (U : Subgroup G) (ψ : U →* ℂˣ) (ℓ : functionals U ψ (normalizedSmoothInduced Q η τ)),
      ℓ.val.comp L.toLinearMap ∈ functionals U ψ (normalizedSmoothInduced P χ σ)

/-- The four transport laws together, with independent representation universes. -/
def TransportStatement : Prop :=
  ModulusStatement.{u} ∧ CompositionStatement.{u,v,w,x} ∧
    NaturalityStatement.{u,v,w,x,y} ∧ LeftTranslationStatement.{u,v}

end Langlands.Endoscopy.InductionTransport
