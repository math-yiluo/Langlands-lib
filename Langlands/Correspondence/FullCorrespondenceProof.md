# The full local Langlands correspondence for GL_n

This module proves `Langlands.Correspondence.FullCorrespondenceStatement`
(`Langlands/Correspondence/FullSpecification.lean`): for every prime `p` and
every `F : PadicField p`, there is exactly one `FullMap F` satisfying
`IsFullCorrespondence F`. The three universes of the field, the parameter
carriers and the representation carriers stay independent.

## Statement proved

`fullCorrespondenceStatement : FullCorrespondenceStatement.{uF, uP, uA}`. The
theorem has no hypothesis. The target and its predicates are unchanged; their
meaning and sources are described in `FullSpecification.md`.

## Implemented proof

The proof is one application. The theorem
`fullCorrespondenceStatement_of_supercuspidalCorrespondence`
(`Langlands/Correspondence/FullCorrespondenceReduction.lean`) derives
`FullCorrespondenceStatement` from `SupercuspidalCorrespondenceStatement` at
the same three universes. It is applied to the theorem
`supercuspidalCorrespondence : SupercuspidalCorrespondenceStatement.{uF, uP, uA}`
(`Langlands/Correspondence/SupercuspidalCorrespondenceProof.lean`).

The reduction follows Henniart, *Une caractérisation de la correspondance de
Langlands locale pour GL(n)*, Bull. Soc. Math. France 130 (2002), 587–602:
Théorème 1.5 extends a supercuspidal correspondence to a full one through the
Langlands and Zelevinsky classifications, and Corollaire 1.8 characterizes the
extension by its pair L- and epsilon-factors. It uses only the existence part
of the supercuspidal statement; uniqueness of the full correspondence comes
from the full characterization. `FullCorrespondenceReduction.md` describes its
ingredients by Lean name.
