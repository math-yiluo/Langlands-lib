import Langlands.Endoscopy.Archimedean.CompactTransfer
import Mathlib.LinearAlgebra.Projection

/-! # Compatible finite spectral projections on compactly bounded representatives -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.CompactTransfer
open scoped Classical

universe u v p a b

variable {I : Type p} (A : I → Tests.{u,v}) (S : Spectrum.{a,b} (Source A))

/-- A simultaneous choice of linear representatives for the finite cuts.
The bound assigned to a single label works in every larger finite sum. -/
structure TypeProjectors where
  bound : S.Label → Finset (Types A)
  apply : Finset S.Label → Module.End ℂ (Source A)
  bounded : ∀ s f, HasTypes A (s.biUnion bound) (apply s f)
  evaluate : ∀ s f y, S.transform (apply s f) y =
    if S.label y ∈ s then S.transform f y else 0
  factors : ∀ s f g, (∀ y, S.label y ∈ s → S.transform f y = S.transform g y) →
    apply s f = apply s g
  compose : ∀ s t f, apply s (apply t f) = apply (s ∩ t) f
  sum : ∀ s f, apply s f = ∑ x ∈ s, apply {x} f

/-- Finite spectral cuts and the compact bound for representatives give a
compatible system of algebraic projectors on the test space itself. -/
def CompactTypeProjectorsStatement : Prop :=
  ∀ {I : Type p} (A : I → Tests.{u,v}) (S : Spectrum.{a,b} (Source A)), S.AllowsCuts →
    (∀ s, ∃ Ω, ∀ f, S.Supported s f →
      ∃ g, HasTypes A Ω g ∧ S.transform g = S.transform f) →
    Nonempty (TypeProjectors A S)

end Langlands.Endoscopy.Archimedean.CompactTransfer
