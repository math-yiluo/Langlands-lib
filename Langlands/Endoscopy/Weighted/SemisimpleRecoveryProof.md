# Proof of the recovery of a fixed semisimple element on a moving slice

`Langlands.Endoscopy.Weighted.Unramified.semisimpleRecovery` proves
[`SemisimpleRecoveryStatement`](SemisimpleRecovery.md), the conjunction of
`FixedSelectorStatement` (theorem `fixedSelector`) and
`CentralizerBoundStatement` (theorem `centralizerBound`). The second follows
from the first and the two proper maps of its hypotheses.

## Norms

Let $F$ be a nonarchimedean local field of characteristic zero and $A$ a
nonzero finite-dimensional $F$-algebra with its module topology.
`fixedSelector` equips $F$ with the norm `LocalGalois.localNormedField F`,
which induces the given topology of $F$ by definition and is complete
(`localNormedField_complete`) and ultrametric
(`localNormedField_ultrametric`). It equips $A$ with the algebra norm
`BaseChange.finiteAlgebraNormedRing F A` and `finiteAlgebraNormedAlgebra F A`,
whose topology is the given module topology by construction. The work is
done by a private lemma for a finite-dimensional normed algebra over a
complete, nontrivially normed, ultrametric field of characteristic zero.
Characteristic zero makes $F$ perfect.

## The selector

Let $S,Y\in A$ commute, with left multiplication by $S$ semisimple and
$Y-S$ nilpotent. Write $\chi(x)\in F^n$, $n=\dim_F A$, for the
coefficients of the characteristic polynomial of left multiplication by
$x$ (`charpolyCoefficients`); $\chi$ is continuous
(`continuous_charpolyCoefficients`) and invariant under conjugation by
units (`charpolyCoefficients_conjugation`).

**A polynomial family.** `semisimplePolynomialSelector` at $X_0=Y$ gives a
separable polynomial $p\in F[T]$, an element $S'$ with semisimple left
multiplication and $Y-S'$ nilpotent, a clopen set $V\subseteq F^n$
containing $\chi(Y)$, and a map $c$ continuous on $V$, such that
$$r(x)=q_{c(\chi(x))}(x),\qquad q_b(T)=\sum_{i<n}b_iT^i
\quad(\texttt{coefficientRootPolynomial})$$
satisfies $p(r(x))=0$ whenever $x$ lies in $D=\chi^{-1}(V)$, and
$r(Y)=S'$. The set $D$ is clopen and contains $Y$, and $r$ is
continuous on $D$, being a finite sum of continuous scalar functions times
powers of $x$. Since $\chi$ is conjugation invariant and conjugation
$x\mapsto g^{-1}xg$ by a unit $g$ is an $F$-algebra endomorphism, $D$ is
stable under conjugation and $r(g^{-1}xg)=g^{-1}r(x)g$
(`Polynomial.aeval_algHom_apply`).

**The value at $Y$.** This is uniqueness of the Jordan decomposition.
The element $S'=r(Y)$ is a polynomial in $Y$, so it commutes with $S$ and
with $Y-S$, both of which commute with $Y$. Left multiplications by $S$
and $S'$ are commuting semisimple endomorphisms over a perfect field, so
left multiplication by $S-S'$ is semisimple
(`Module.End.IsSemisimple.sub_of_commute`). Also
$S-S'=(Y-S')-(Y-S)$ is a difference of commuting nilpotents, hence
nilpotent (`Commute.isNilpotent_sub`). A semisimple nilpotent endomorphism
vanishes (`Module.End.eq_zero_of_isNilpotent_isSemisimple`), and left
multiplication is injective, so $S'=S$. Thus $r(Y)=S$.

**Local constancy on the commuting slice.** Let $C$ be the centralizer
subalgebra of $S$, with the subspace norm; it is complete, being
finite-dimensional, so its unit group is open. If $x\in C$ then $r(x)$, a
polynomial in $x$, lies in $C$, so $r$ restricts to a map
$r_C\colon C\to C$, continuous at $Y\in C$, with $r_C(Y)=S$ and
$p(r_C(x))=0$ for $x\in C\cap D$. By
`eventually_conjugate_of_aeval_eq_zero` in $C$, every root of $p$ in $C$
close enough to $S$ is $uSu^{-1}$ for some unit $u$ of $C$; but $S$ is
central in $C$, so such a root equals $S$. Continuity of $r_C$ at $Y$
gives a neighbourhood of $Y$ in $C$ on which $r_C=S$. Since $C$ carries
the subspace topology (`nhds_subtype`), there is a neighbourhood $W$ of $Y$
in $A$ such that $r(x)=S$ for every $x\in W$ commuting with $S$. This is
the step that the paired statement page explains through
`separableRootOrbitClopen`: the orbit of the central root $S$ in $C$ is
the singleton $\{S\}$.

**Extension by zero.** The selector is $\tilde r=r$ on $D$ and $\tilde r=0$
off $D$ (`Set.piecewise`). It is continuous at points of $D$, where it
agrees with $r$ on the open set $D$, and at points off $D$, where it
vanishes on the open complement. It is equivariant: $D$ and its complement
are stable under conjugation, and $g^{-1}0g=0$. Near $Y$ the point lies in
$D\cap W$, so $\tilde r(x)=r(x)=S$ whenever $x$ commutes with $S$.

## Uniform compactness

In `centralizerBound`, let $r$ be the selector for $S=i(s)$ and $Y=i(p)$.
Given a compact $K\subseteq X$, put
$$T=\pi^{-1}\Bigl(i^{-1}\bigl(r(i(K))\bigr)\Bigr),$$
where $\pi$ is the orbit map `cosetOrbit B s h`, $Hg\mapsto
B.\mathrm{conj}(g,s)$. The set $i(K)$ is compact because a proper map is
continuous, $r(i(K))$ is compact by continuity of $r$, and the two
preimages under proper maps are compact
(`IsProperMap.isCompact_preimage`).

Since $i$ is continuous at $p$, for all $x$ near $p$ with $i(x)$
commuting with $S$ we have $r(i(x))=S$. For such $x$ and $g\in G$ with
$B.\mathrm{conj}(g,x)\in K$, the intertwining hypothesis and the
equivariance of $r$ give
$$i\bigl(B.\mathrm{conj}(g,s)\bigr)=\rho(g)^{-1}S\rho(g)
=\rho(g)^{-1}r(i(x))\rho(g)=r\bigl(i(B.\mathrm{conj}(g,x))\bigr)
\in r(i(K)).$$
As $\pi(Hg)=B.\mathrm{conj}(g,s)$, this says $Hg\in T$. No continuity of
$\rho$ is used.
