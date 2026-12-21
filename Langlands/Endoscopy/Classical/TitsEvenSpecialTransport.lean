import Langlands.Endoscopy.Classical.TitsEvenFullTopology
import Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof
import Langlands.Endoscopy.Classical.TitsEvenFullComparisonProof
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof
import Langlands.Endoscopy.GenericIntertwining.ParabolicTransport

/-! # Normalized induction on `SO_{2m+2}` inside `O_{2m+2}` and on the matrix model

The isomorphism `specialEquiv F m d` from the identity component `SO_{2m+2}(F)` of
`O_{2m+2}(F)` to the matrix model `points m d` carries the parabolic `specialParabolic hf s`
cut out of the standard parabolic of `O_{2m+2}` onto the standard parabolic
`standardParabolic F (stableFlag s)` of the matrix model, with its Levi and radical. So the
transport of normalized induction, Weyl lifts and extended self-maps of the module
`GenericIntertwining.ParabolicTransport` applies to it. -/

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints PadicFull

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- `specialEquiv` carries the parabolic, Levi and radical of `specialParabolic hf s` onto
those of the standard parabolic of the matrix model attached to `stableFlag s`. -/
theorem specialTransport (hf : FullParabolicStatement.{u}) (s : StandardFlag m d) :
    Parabolic.Transport (specialEquiv F m d) (specialParabolic hf s)
      (standardParabolic F (stableFlag s)) :=
  ⟨mem_specialParabolic_P hf s, mem_specialParabolic_M hf s, mem_specialParabolic_N hf s⟩

/-- `specialTransport` for the parabolic given by the proof `fullParabolicStatement`. -/
theorem specialTransport_full (s : StandardFlag m d) :
    Parabolic.Transport (specialEquiv F m d) (specialParabolic fullParabolicStatement s)
      (standardParabolic F (stableFlag s)) :=
  specialTransport fullParabolicStatement s

/-- Normalized induction from the standard parabolic of the matrix model, restricted along
`specialEquiv`, is normalized induction from `specialParabolic` of the transported inducing
representation; a section `f` goes to `f ∘ specialEquiv`. -/
noncomputable def specialInd {V : Type*} [AddCommGroup V] [Module ℂ V] (s : StandardFlag m d)
    (π : Representation ℂ (standardParabolic F (stableFlag s)).M V) :
    Representation.Equiv
      (((standardParabolic F (stableFlag s)).ind π).comp (specialEquiv F m d).toMonoidHom)
      ((specialParabolic fullParabolicStatement s).ind
        (π.comp (specialTransport_full s).leviEquiv.toMonoidHom)) :=
  (specialTransport_full s).ind π

theorem specialInd_eval {V : Type*} [AddCommGroup V] [Module ℂ V] (s : StandardFlag m d)
    (π : Representation ℂ (standardParabolic F (stableFlag s)).M V)
    (f : (standardParabolic F (stableFlag s)).sections π) (x : special m d) :
    (specialParabolic fullParabolicStatement s).eval
        (π.comp (specialTransport_full s).leviEquiv.toMonoidHom) (specialInd s π f) x =
      (standardParabolic F (stableFlag s)).eval π f (specialEquiv F m d x) := rfl

/-- `exists_reflection` with its hypothesis discharged by `epsilon`: some `ε ∈ O_{2m+2}(F)`
outside `SO_{2m+2}(F)` with `ε ^ 2 = 1` lies in the Levi of every flag with no wing or with
a wing after the last cut `m`. -/
theorem exists_reflection_full :
    ∃ ε : fullPoints m d, Component.Reflection (special m d) ε ∧
      ∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m → ε ∈ fullM s :=
  exists_reflection epsilon.{u, 0}

/-- `fullP_le_special` with its hypothesis discharged by `fullComparison`: for a flag with a
wing that does not follow the last cut `m`, the standard parabolic of `O_{2m+2}` lies in
`SO_{2m+2}`. -/
theorem fullP_le_special_full (s : StandardFlag m d) (hw : s.wing ≠ none)
    (hl : s.cuts.last ≠ m) : fullP s ≤ special m d :=
  fullP_le_special fullComparison s hw hl

end Langlands.Endoscopy.ClassicalTits.Even
