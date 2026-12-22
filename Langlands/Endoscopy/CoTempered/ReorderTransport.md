# Transport of the reordering integral

The two changes of order in Steps 1 and 2 of AGIKMS, Theorem 6.5.1,
use a standard intertwining integral. This module gives an internal change
of group model for its convergence and modulus conditions. In particular,
the rational points of a connected group can be compared with an open
subgroup of the group used for induction, given the required continuous
group isomorphism and subgroup identifications.

Let $e:H\simeq G$ identify the source parabolics, their Levi subgroups
and both radicals. On each side take semidirect decompositions with common
Levi and closed radicals. The two groups are locally compact and
nonarchimedean. The definition `ReorderTransport.sections` gives the
linear equivalence between the normalized spaces induced from $A$ on the
Levi of $G$ and its pullback on the Levi of $H$. The half modulus is taken
on the Levi before inflation. Transport of its character and the Levi
projection gives the required equality of inducing actions. On sections
this equivalence is precomposition by $e$, as `sections_eval` shows.

`transfer` assumes that the homeomorphism on left quotients of the target
radicals preserves the specified measures and that the inducing module on
$H$ is equivariantly equivalent to the pullback. Given full convergence
and squared modulus compatibility on $H$, it proves both on $G$. First
transport convergence along the equivalence of inducing modules. Then use
the section formula in `domain_eq_top_ambientEquiv_iff`. For the modulus,
write the equality as a product of the two radical characters equal to the
square of the intersection character. Transport each of these three
characters and use surjectivity on the Levi.

The separate lemma `split` constructs the semidirect decompositions for
an intermediate group containing the radical, by restricting to its
intersection with the parabolic and then working inside that group.
The assertions do not choose the group isomorphism or the quotient measures,
or prove convergence on the initial group.
