# The ratio of the rational component indices

James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1 p. 13, explains the factor in
(1.4) by a stabilizer of a rational conjugacy class. See also the central
data on p. 8 and the analogous denominator in (2.8). The statement here
expresses the group calculation underlying the ratio, independently of
measures or admissibility.

Let $F$ be a characteristic zero field and $q:G\to Q$ an fppf quotient of
connected reductive groups by a closed central induced torus $i:Z\to G$.
Write $x\in G(F)$, $y=q(x)$, $C=G_{x,+}$ and $D=Q_{y,+}$ for the two full
centralizers, and
$$
A=C(F)/C^\circ(F),\qquad B=D(F)/D^\circ(F).
$$
`fullCentralizerMap` restricts $q$ to a homomorphism $C\to D$. The
construction applies $q$ to the commutation relation on each test scheme
and uses the representing property of $D$. The induced map $f:A\to B$
therefore has a specified action on representatives.

`RationalComponentRatioStatement` asserts that $q^{-1}(D^\circ)=C^\circ$
as subgroup functors and that one has the exact sequence
$$
1\longrightarrow A\xrightarrow{f}B\xrightarrow{\delta}
 Z(F,[x])\longrightarrow 1.
$$
The Lean map $\delta$ takes values in $Z(F)$ with image exactly
`classStabilizer`, the subgroup stabilizing the $G(F)$-conjugacy class of
$x$. For each $c\in D(F)$ and every lift $g\in G(F)$ of $c$ the required
normalization is
$$
i(\delta([c]))=g^{-1}xgx^{-1}.
$$
Lifts exist by `CentralQuotient.surjective`. The statement includes
finiteness of the stabilizer and the identity
$|B|=|A|\,|Z(F,[x])|$. In particular the larger index in the quotient
contributes the stabilizer in the denominator when one passes to its
reciprocal.

This formulation strengthens the numerical assertion for semisimple $x$.
The reason one can seek it for any $x$ is that the commutator of a lift
with $x$ lies in the intersection of the derived subgroup with the centre,
which is finite for connected reductive groups. Its restriction to the
connected inverse image of $D^\circ$ should therefore be trivial in
characteristic zero. This concerns a quotient of rational points throughout.
The order of $(D/D^\circ)(F)$ in stable descent requires another calculation.
