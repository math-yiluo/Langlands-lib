import Langlands.Endoscopy.Generic.Datum
import Langlands.Endoscopy.Generic.Strong

/-! # Change of representatives for Whittaker functionals -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Whittaker
universe u g v

/-- The two unipotent subgroups with their characters are conjugate by
an element of the rational point group. -/
def WhittakerDatum.Conjugate {F : Type u} [Field F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] (w w' : WhittakerDatum F G) : Prop :=
  ∃ (g : G) (e : w.U ≃* w'.U), ∀ n : w.U,
    (e n : G) * g = g * n.val ∧ w'.χ (e n) = w.χ n

/-- A representative change preserves the space of functionals on each
representation up to linear equivalence. -/
def WhittakerConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] (w w' : WhittakerDatum F G),
    w.Conjugate w' → ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
    Nonempty (functionals w'.U w'.χ π ≃ₗ[ℂ] functionals w.U w.χ π)

end Langlands.Endoscopy.Generic
