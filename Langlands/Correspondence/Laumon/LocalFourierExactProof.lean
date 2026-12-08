import Langlands.Correspondence.Laumon.LocalFourierExactReduction
import Langlands.Correspondence.Laumon.LocalFourierConcentrationProof

/-!
# Exactness of the three local Fourier transforms on lisse inputs

Proof of `LocalFourierExactStatement` (Laumon 1987, Théorème (2.4.3)(i)(a), (ii)(a), (iii)(a),
printed pp. 163–164, proved in (2.5.1), printed p. 165): the reduction
`localFourierExactReduction` applied to the proof `localFourierConcentration` of the
concentration statement (Proposition (2.4.2.2), printed p. 163).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon, Théorème (2.4.3)(i)(a), (ii)(a), (iii)(a)** (printed pp. 163–164, proved in
(2.5.1), printed p. 165). For a nontrivial additive character `ψ` there is a local system `S`,
chosen before the phase and the inputs, such that for every phase `φ` the maps
`localFourierStalkMap` induced by a distinguished triangle of degree-zero lisse inputs form a short
exact sequence of local Fourier stalks. -/
theorem localFourierExact : LocalFourierExactStatement.{u} :=
  localFourierExactReduction localFourierConcentration

end Langlands.Henniart.Laumon
