import Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerStatement

/-! # Borel–Serre for inner forms from the torus normalizer: the reduction -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The group-theoretic half of the proof of Borel–Serre (Serre, *Galois cohomology*, III.4.3,
Theorem 4): the subgroups of `InnerFormTorusNormalizerStatement` (a maximal torus of the inner
form, its normalizer, its centralizer in the identity component and the unipotent part of that
centralizer, with Hilbert 90 and Springer's lemma) give finiteness of `H¹` for the twisted action
over a finite extension of `ℚ_p`, `ℝ` or `ℂ`, as stated in `InnerFormH1FiniteStatement`. -/
def InnerFormH1FiniteReductionStatement : Prop :=
  InnerFormTorusNormalizerStatement.{u} → InnerFormH1FiniteStatement.{u}

end Langlands.Endoscopy.LocalDuality
