# Vanishing from a sum over three identified places and the remaining places

`TorusThreePlacesStatement` gives the torus argument of Arthur,
*A stable trace formula III*, §8, Lemma 8.1, pp. 118–124. The
distinguished places and the compatible identifications of their
fields are inputs as in Lemma 7.2(iv). The functions are compared
on the tori themselves.

Let $T/F$ be affine and split as a torus by the Galois extension
$E/F$ of number fields. Select a finite family of nonzero characters
$\chi_i$ of $T_E$. The regular locus is where each $\chi_i$ avoids
$1$. In the application after reduction to simply connected derived
group one uses the roots. Let $P,Q,U$ lie at distinct finite places in $V$ with
full decomposition groups. Choose compatible isomorphisms from
the extension at $P$ to those at $Q,U$.

Write $a,b,c$ for functions of the three local torus points. Assume
$a$ continuous on the regular locus for the affine point topology.
`FullCompletion.Agree` requires $a(x)=b(y)$ when $y$ is regular and
the chosen upper field isomorphism carries every split character
value of $x$ to that of $y$. Impose the analogous condition for $c$.
This is the isomorphism invariance used in the proof of the lemma,
in coordinates with a common split character lattice. Values off the
regular loci do not enter the hypotheses on these functions.

Let $W$ be a finite set of places of $E$ over $V$ omitting the
three distinguished upper places. Each remaining summand $r_j$ is
an `IsRetainedTerm`, so on regular rational points it comes from a
continuous function on the regular locus at a finite place below
$W$ or at an infinite place. This allows the other places in (8.2)
to be indexed separately, including the archimedean ones.

Assume (8.2) and (8.3) in the form
$$
a(y_P)+b(y_Q)+c(y_U)+\sum_j r_j(y)=0,\qquad
a(x)+a(x^{-1})=0.
$$
The sum applies to regular $y\in T(F)$ bounded outside $V$ and the
completely split places. Boundedness means that all split characters
have unit values there. The second identity applies to every regular
local point $x$ at $P$. The conclusion is $a(x)=0$ throughout that
locus. The reduction to `TorusLocalVanishingStatement` uses a common
multiplicative representation constructed from the field squares.
It needs neither the class-number condition (8.1) nor unramifiedness
outside $V$ as a separate hypothesis.
