import Langlands.Endoscopy.InductionTransport
import Langlands.Representation.Induction.Equivalences

/-! # Induced models and Weyl lifts for the generic intertwining relation

The normalized operator goes from the model for `π` to that for `w.act π`.
In the stabilizer case one still needs an extension on the inducing space
in order to obtain a self-intertwiner (AGIKMS §§1.7–1.8, 1.10).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v v'

/-- The part of a parabolic decomposition needed for normalized induction.
Standardness and the ambient root datum are separate geometric conditions. -/
structure Parabolic (G : Type u) [Group G] [TopologicalSpace G] where
  P : Subgroup G
  M : Subgroup G
  N : Subgroup G
  split : IsSemidirectDecomposition P M N
  closed : IsClosed (N : Set G)

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {V' : Type v'} [AddCommGroup V'] [Module ℂ V']

/-- A representative transporting the Levi. No transport of the positive
radical is required for the Weyl operator. -/
structure Lift (D E : Parabolic G) where
  rep : G
  carries : ∀ g : G, g ∈ D.M ↔ rep * g * rep⁻¹ ∈ E.M

/-- A lift that transports the entire decomposition, as needed for `L(ε)`. -/
structure Conjugator (D E : Parabolic G) extends Lift D E where
  parabolic : ∀ g : G, g ∈ D.P ↔ rep * g * rep⁻¹ ∈ E.P
  radical : ∀ g : G, g ∈ D.N ↔ rep * g * rep⁻¹ ∈ E.N

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

namespace Parabolic

variable (D : Parabolic G)

/-- The positive half modulus on the full parabolic. -/
abbrev half := inductionCharacter D.N D.P D.closed D.split.le_normalizer

/-- The functions transforming under the inflated Levi action times `δ_P^{1/2}`. -/
abbrev sections (π : Representation ℂ D.M V) :=
  InductionTransport.Sections D.half (π.comp D.split.projection)

/-- The right translation action on the space of sections. -/
abbrev ind (π : Representation ℂ D.M V) : Representation ℂ G (D.sections π) :=
  Induction.normalizedSmoothInduced D.P D.half (π.comp D.split.projection)

/-- Evaluation of a section in the inducing carrier. -/
abbrev eval (π : Representation ℂ D.M V) (f : D.sections π) (g : G) : V :=
  Induction.eval D.P (twist D.half.toMonoidHom (π.comp D.split.projection)) f g

/-- Apply a Levi equivalence pointwise, allowing a change of carrier. -/
def map {π : Representation ℂ D.M V} {σ : Representation ℂ D.M V'}
    (e : π.Equiv σ) : (D.ind π).IntertwiningMap (D.ind σ) :=
  (Induction.smoothInducedEquiv D.P
    (twistEquiv D.half.toMonoidHom (Representation.Equiv.mk e.toLinearEquiv
      (fun p => e.isIntertwining' (D.split.projection p))))).toIntertwiningMap

@[simp] theorem map_eval {π : Representation ℂ D.M V} {σ : Representation ℂ D.M V'}
    (e : π.Equiv σ) (f : D.sections π) (g : G) :
    D.eval σ (D.map e f) g = e (D.eval π f g) := rfl

end Parabolic

variable {D E : Parabolic G}

/-- The Levi equivalence `m ↦ w m w⁻¹` of the chosen lift. -/
def Lift.levi (w : Lift D E) : D.M ≃ₜ* E.M :=
  subgroupEquiv (Continuous.innerConjugationEquiv w.rep) w.carries

/-- `wπ` is on the original carrier, with the action pulled back by `w⁻¹`. -/
abbrev Lift.act (w : Lift D E) (π : Representation ℂ D.M V) : Representation ℂ E.M V :=
  π.comp w.levi.symm.toMonoidHom

/-- The extended operator with the action of the lift supplied by `e`. -/
def Lift.selfMap (w : Lift D D) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (e : (w.act π).Equiv π) :
    (D.ind π).IntertwiningMap (D.ind π) :=
  (D.map e).comp R

@[simp] theorem Lift.selfMap_eval (w : Lift D D) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (e : (w.act π).Equiv π)
    (f : D.sections π) (g : G) :
    D.eval π (w.selfMap π R e f) g = e (D.eval (w.act π) (R f) g) := rfl

/-- Left translation in the exceptional even orthogonal branch. The half
modulus and Levi projection are transported along the actual conjugation. -/
def Conjugator.left (ε : Conjugator D E) (π : Representation ℂ D.M V) :
    (D.ind π).Equiv (E.ind (ε.toLift.act π)) :=
  InductionTransport.leftTranslation ε.rep ε.parabolic
    (fun p => (closedHalfCharacter_transport (Continuous.innerConjugationEquiv ε.rep)
      ε.radical ε.parabolic E.closed D.closed E.split.le_normalizer D.split.le_normalizer p).symm)
    (by
      intro p
      change π (ε.toLift.levi.symm (E.split.projection
        (subgroupEquiv (Continuous.innerConjugationEquiv ε.rep) ε.parabolic p))) =
        π (D.split.projection p)
      rw [← projection_transport E.split D.split (Continuous.innerConjugationEquiv ε.rep)
        ε.parabolic ε.carries ε.radical p]
      exact congrArg π (ε.toLift.levi.symm_apply_apply _))

@[simp] theorem Conjugator.left_eval (ε : Conjugator D E) (π : Representation ℂ D.M V)
    (f : D.sections π) (g : G) :
    E.eval (ε.toLift.act π) (ε.left π f) g = D.eval π f (ε.rep⁻¹ * g) := rfl

/-- Compose the functional comparison for `R` with the naturality of the
induced Whittaker functional under the given extension. -/
theorem Lift.selfMap_preserves (w : Lift D D) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (e : (w.act π).Equiv π)
    {U : Subgroup G} {χ : U →* ℂˣ}
    (Ω : Whittaker.functionals U χ (D.ind π))
    (Ωw : Whittaker.functionals U χ (D.ind (w.act π)))
    (hR : Ωw.val.comp R.toLinearMap = Ω.val)
    (he : Ω.val.comp (D.map e).toLinearMap = Ωw.val) :
    Ω.val.comp (w.selfMap π R e).toLinearMap = Ω.val := by
  change (Ω.val.comp (D.map e).toLinearMap).comp R.toLinearMap = Ω.val
  rw [he, hR]

end Langlands.Endoscopy.GenericIntertwining
