# Weyl differences on a compact Cartan

`exists_compactWeylDifference_connected` derives a chamber inequality for
use in the Blattner multiplicity formula. Let the real reductive group be
connected, let $C$ be the compact part of a positive root system, and take
$\nu$ dominant on $C$ and analytically integral. With $v=\nu+\rho_C$,
the difference $v-wv$ is a sum of roots in $C$, and the list in this
expression is nonempty for $w\ne 1$. The argument uses the compact Weyl
quotient of the Library, in the setting of Knapp, *Representation Theory of
Semisimple Groups* (1986), printed p. 131. The proof below derives the
inequality from the compact root and coroot calculations in the Library.

1. A linear functional positive on the simple compact roots is positive on
   $C$. A counterexample of least chamber height would be simple, since a
   decomposition into two positive compact roots has both summands lower.
   Apply this to pairing with $\rho_C$, using the simple coroot value one.
   Symmetry then makes its trace-dual vector regular for the compact roots.
2. A normalizer representative preserves compact roots because it is in the
   maximal compact subgroup. If it sends no simple compact root negative,
   the preceding positivity argument applied to the transformed chamber
   height shows that it permutes $C$. It fixes $\rho_C$, hence its trace-dual
   vector. `compactWeylGroup_mk_eq_one_of_compactRegular` gives the identity
   class.
3. Conjugation of forms composes, and the centralizer of the Cartan subgroup
   acts trivially, as follows by testing commutation on one-parameter
   subgroups. The exponential compact root reflection representative
   normalizes this subgroup. Evaluating a purely imaginary form on the
   inverse adjoint action recovers the coroot reflection formula.
4. For a nonidentity class choose a simple compact $\alpha$ with
   $\beta=-w\alpha$ positive. The form $v$ is imaginary since $\nu$ and
   $2\rho_C$ are analytically integral. Its coroot evaluation at $\alpha$
   is a positive integer $k$ by dominance, integrality and the simple
   coroot formula. Thus $ws_\alpha v=wv+k\beta$.
5. The Weyl orbit is finite. Among failures choose one with $wv$ of
   maximal chamber height. The identity works with the empty list, and
   the reflection in step 4 strictly increases height. Prepending $k$
   copies of $\beta$ to the list for this higher point rules out the failure.
