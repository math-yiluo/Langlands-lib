# Trace comparison on a dense family of conjugacy classes

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.3, invokes
Chebotarev for graded local systems. This module isolates the representation
theory needed in each degree. Density is an input, so the result does not
assert a geometric density theorem.

Let $\Gamma$ be a group with a topology and $L$ a field with a topology.
For a finite dimensional representation $A$, `ContinuousAction` means
continuity into the endomorphisms with the module topology. A
`SemisimpleModel A B` is a continuous semisimple representation $B$ with
the same characteristic polynomial as $A$ at each element. The module
uses `FiniteRepresentation.exists_semisimplification` to give such a model
for continuous $A$. The trace is minus the next coefficient of the
characteristic polynomial, so a model preserves the character. In
characteristic zero, `SemisimpleModel.unique` follows from the
Brauer–Nesbitt theorem `equiv_of_character_eq`.

Assume $L$ is a Hausdorff topological field of characteristic zero
(continuity of ring operations suffices). Suppose the conjugacy classes of
$f_i\in\Gamma$ have dense union. The theorem `common_semisimpleModel_iff`
says that two continuous actions admit a common semisimple model exactly
when their traces agree at all $f_i$. Indeed characters are continuous
as compositions with the linear trace. Conjugation invariance and density
extend the equality to all elements of $\Gamma$. Choosing a model for each
original action, Brauer–Nesbitt now intertwines the models. Conjugate
operators have equal characteristic polynomials, so the first model also
works for the second action. The converse uses preservation of characters.
