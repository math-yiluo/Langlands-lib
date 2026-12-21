# Rational points over the identity semisimple class

`RationalTorusFibreStatement` concerns the semisimple part of a rational
representative in the elliptic coefficient formula. It applies separately
in each component of a global $K$-group.

Fix a number field $F$, a global $K$-group $G$, a common central torus
$Z$ with character $\zeta$, and a nonempty finite set $S$ of places.
Write $e_i$ for the embedding of $Z$ in the component $G_i$. Suppose
$s\in G_i(F)$ and the tuple $s_S$ belongs to the semisimple class
$c\in\zeta.\mathrm{SS}(S)$, viewed as a set of lifts in the product of
local components. Then

* $c$ is the identity class modulo $Z_S$ exactly when there is a unique
  $z\in Z(F)$ with $e_i(z)=s$.
* Whenever $t\in Z_S$ maps to $s_S$, there is such a rational $z$ and
  $t=z_S$ in the chosen local models.
* For the identity class the subgroup of $Z(F)$ whose translations of $s$
  are rationally conjugate to $s$ is trivial.

## Relation to elliptic coefficients

This is a derived lemma for James Arthur, *A stable trace formula I.
General expansions*, §1, pp. 17–19 and §2,
pp. 27–30, especially (2.4)–(2.6). In a unipotent block the semisimple
class modulo $Z_S$ is the identity. The lemma identifies the rational
semisimple points above that class and their translation stabilizers.
Even one completion detects membership in the common torus because its
embedding is a closed immersion.

For a general Jordan product one must still relate its localized semisimple
part to the label $c$, account for the unipotent part in the equivalence
relation on rational representatives, impose the conditions outside $S$
and compare the orbital measures in (1.4). None of those steps is assumed
to follow from membership in the torus alone.
