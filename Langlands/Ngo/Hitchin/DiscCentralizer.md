# Centralizer action on the twisted disc

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.2–3.3
(pp. 41–42) and §4.15 (pp. 84–85), the local group acts by twisting
using the regular centralizer. This module constructs the local action
data by restriction of the family group and the field space with fixed
characteristic. This formulation allows the original twisted spaces to
be used over the disc.

For any scheme over the curve family, `HiggsFiber.fieldEvaluation`
evaluates the restricted $J_a$ in the structure group at every point of
the prescribed field space. It takes values in the group obtained by
base change first to the family and then to the test base. `originalGroup`
is the multiplicative bijection on points obtained by undoing both base
changes. Under this bijection `fieldEvaluation_spec` is the input
`StabilizerEvaluation` at `originalField`, where `originalField_char`
gives the required characteristic equation. Naturality follows from
naturality of the two base change bijections and of the evaluation.
Projecting to the original field space detects equality, so the fixed
point law follows there. The conjugation law follows by the action formula
for `originalField` and conjugation equivariance of the evaluation.

On a power series disc with a given section $r$ of the pulled-back fixed
field space, `DiscLoop.fixedDatum` takes that space as the local target
and $r$ as the reference. Its open is the inverse image of a specified
open in the original bundle, intended for the regular locus.
`fixedCentralizer` constructs a `SpringerDatum.CentralizerFamily` for
the restricted group $J_a$. Since the characteristic equation is already
imposed by the space, the further invariant map goes to the terminal
object. Its fibres impose no further condition. The preceding laws apply
to every field on this space.

`fixedCentralizer_hom` computes the group homomorphism on points by
evaluating at the restriction of $r$. The general `hom_fixes` applies
and `fixed_extends` uses `hom_extends` with separated terminal target.
Thus every framed torsor with a Springer section admits the integral
action, over any coefficient algebra. The construction assumes a reference
section and does not identify the datum with a chosen split presentation.
