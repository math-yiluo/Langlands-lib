# Determinant covariance and cancellation of induced traces

This module derives the induced branch of the [generator tests](GeneratorWords.md)
from [determinant transport](InducedDeterminantStatement.md). It uses the
normalizer, local intertwining relation and determinant conventions in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6, 1.10 and 6.2.
The cancellation argument is internal to the presentation by packet occurrences.

For a word $w$ write $s$ for the determinant of its component in
$\mathbb Z/2$. The condition `CovariantWord` says that for every supported
residual class $c$ there is a supported class $d$ and an equivalence
$E:\chi\otimes I_c\simeq I_d$ with
$$ A_d E = (-1)^s E A_c, $$
where $A_c$ and $A_d$ are the normalized self-maps for $w$. The choice of
$d$ can depend on $c$ and $w$.

## Why the sum vanishes

Take $\chi$ equal to $1$ on the identity subgroup and $-1$ off it. The
kernel is open. For a test $f$ supported on component $s+1$, multiplication
by $\chi$ gives $(-1)^{s+1} f$. Transport of twisted distributions through
$E$ and the test-function formula for twisting give
$$ \operatorname{tr}(A_d I_d(f)) = (-1)^s(-1)^{s+1}
   \operatorname{tr}(A_c I_c(f)) = -\operatorname{tr}(A_c I_c(f)). $$

`CovariantWord.vanish` sums over residual **occurrences**. Choose a target
occurrence above each $d$. If two distinct occurrences have the same target,
compose the first equivalence with the inverse of the second and untwist.
This gives an injective intertwiner between their induced representations.
The assumed splitting and multiplicity one in the target packet imply that
all the irreducible labels on opposite sides are distinct by `label_injective`.
Schur's lemma kills each matrix entry. Thus the source space is zero and
its trace vanishes. The choice of targets is therefore injective on nonzero
terms. Fixing the zero terms gives a permutation of the finite occurrence
set, so the sum equals its negative and vanishes.

`DeterminantTransport.covariant` uses transport on residual generators and
good reflections and the unit equation for the identity. With the character
formula, splitting and target multiplicity one, `DeterminantTransport.generatorTests`
then gives all the required generator tests at the presentation. The construction
of transport and the splitting remain hypotheses.
