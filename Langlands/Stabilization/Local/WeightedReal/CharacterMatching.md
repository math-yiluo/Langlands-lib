# Character covariance of real matching equations

`CharacterMatchingStatement` is the test-function calculation for the
character action in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, V.2.1 (8), printed pp. 496–497. It uses the real
norm relation and the raw orbital integrals and `Matches` equations of
`Transfer.Archimedean`.

Fix smooth source and auxiliary target charts, a norm chart $N$, and a
source geometric multiplier $\chi$. There are a geometric multiplier
$\psi$ on the auxiliary group and a scalar $c\in\mathbb C^\times$ with
$\chi(p)=\psi(y)c$ whenever the projection of $y$ is related to $p$.
Both multipliers are smooth. The character $\psi$ is trivial on the
auxiliary central torus, so multiplication by it defines a complex-linear
endomorphism $A$ of the auxiliary test space. Whenever $g$ is the central
average of a compact smooth test $h$, the test $Ag$ is the central average
of $\psi h$ with the same measure and central character.

For every choice of stable representatives at $\delta$, the raw stable
orbital sum on $Ag$ equals its value on $g$ times $\psi(\delta)$. For
every source datum and every assignment of nonzero coefficients to the
matching pairs, the raw source sum on $\chi f$ equals its value on $f$
times $\psi(\delta)c$. Thus the full matching equations on $(f,g)$ are
equivalent to those on $(\chi f,cAg)$, including the requirements on
measures and existence of representatives.

These identities come from `RealNormCharacterStatement`, constancy on
geometric twisted conjugacy classes, and the zero extension of the
coefficients away from the matching locus. They require no choice of a
transfer factor and assert neither existence of matching tests nor a
construction of transfer.
