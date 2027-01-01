# The simple part of the comparison on a common family

`HeckeSimpleSumStatement` gives a criterion for omitting simple data in
the parameter comparison of Arthur, *The Endoscopic Classification of
Representations*, §3.3, Corollary 3.3.2, p. 144. The determinant test is
from §3.4, (3.4.6)–(3.4.7), pp. 148–149. The last part isolates the sum
used in §5.1, (5.1.8) and Lemma 5.1.2, pp. 256–257. This formulation with
an arbitrary omitted set is a derived consequence of the Hecke identities.

Fix the simple family $J$, the linear parameter $\psi$ and a subset $D$
of the simple data. Use $t(\psi)$ and $c(\psi)$ together. Assume the full
`FamilyIdentity` at this radius with the identity map on ambient classes.
For each compatible family $Y$, write $y_e$ for its actual representative
at $e$. The stable value $V_e(Y)$ is the component of $C'_e$ at $c(\psi)$
after regrouping along the transfer at $e$. Use the given endoscopic
coefficient $\iota_e$ once, outside this value.

`RemainingForms` asks for a common source for each $Y$ on which the
ambient component equals the sum over the remaining data. All product
data stay in the sum. The first conclusion says that this is equivalent
to

$$
  \sum_{j\ \mathrm{simple}} 1_D(j)\,\iota_j V_j(Y)=0
  \qquad\text{for every }Y .
$$

The sum is a `HasSum` over all simple data. The representatives have
finite support for each family. The full identity makes the ambient
component independent of the choice of matching source. In particular
the shorter identity holds if `Determinants` and `HasDeterminant` apply
and every omitted character differs from $\eta_\psi$.

## A single retained contribution

For the last part assume `LateSimpleIsolationStatement`, lower support
`R.Below n`, separation, injectivity of the ambient class map, ellipticity
of $\psi$ and `Specializes` for the same expansions. Choose a simple $i$.
Suppose that every **retained** simple datum different from $i$ has
zero value on these families. This condition is empty if only $i$ is
retained or all simple data are omitted.

Take any common source $f$ and `Late.TwistedEvaluation` with predictions
$p_e$ for this source and these representatives. This includes the
independent twisted linear evaluation, vanishing of the other simple
predictions and the lower formulas and lifts on products. Put $m(Y)=V_i(Y)$
if $i$ is retained and $m(Y)=0$ otherwise. The omitted sum equals

$$
  \iota_i\bigl(p_i-m(Y)\bigr).
$$

In particular, one such evaluation with $p_i=m(Y)$ per family suffices
for `RemainingForms`. If evaluations exist on all families, the shorter
identity is equivalent to $p_i=m(Y)$ for **every** matching evaluation.
The weight $\iota_i$ is positive by the simple family axioms.

The discrepancy formula uses no equality between the main prediction
and the stable value. Existence of the twisted evaluations and the main
identification are separate issues. The criterion does not extend the
range in which Arthur derives (5.1.8), decide a companion contribution
or imply a multiplicity formula by itself.
