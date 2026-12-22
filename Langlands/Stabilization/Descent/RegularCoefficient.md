# The coefficient of the regular auxiliary sum

`RegularCoefficientStatement` isolates the scalar comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.10, printed pp. 720–726, (4)–(13). Fix a parameter and a family of
elliptic local data as in (3). The ambient and Levi endoscopic data in Lean
are $D,F$. Write $D_{\mathbb R}$ for the real map denoted by $D$ in (5)–(6).

## Split components

`RegularSpaces` works in a finite-dimensional real inner product space $E$,
the orthogonal sum of the $P_v$ for the smallest local Levis on p. 720, over
a finite set $V$ of places. Set $R=\bigoplus_v R_v$ and $L=\bigoplus_v L_v$
for the intermediate family and the family in (3). The spaces $A,G$ are the
diagonal images of the global Levi and ambient components. Assume $A,R\le M$,
where $M$ is the combined local component of the initial Levi. The diagonal
endoscopic component $G'$ satisfies $G\le G'\le A\cap R\cap L$, and
$D$ is elliptic exactly when $G'=G$.

The finite set `upper` indexes the common upper families in (4) by their split
components $Z=(Z_v)_v$. Require $Z_v\le R_v\cap L_v$ and
$G'\le\bigoplus_v Z_v$. Assume the family $Z^0_v=R_v\cap L_v$ is realized
in `upper` when $G'=G$. These are geometric inputs. In particular this
formulation uses one summand per family of subspaces.

## Centre diagram and stable factors

Use `CentreDiagram` from `DescentKernels` at $Z^0$. Its common group $H$
models the fixed centre of the endoscopic Levi and `c.G'` is the embedded
ambient fixed centre. For every family $Z$, let $T_v(Z)$ be the fixed centre
of the upper Levi in the local group `(c.place v).H`, agreeing with
`(c.place v).Z` at $Z^0$. Denote the intersection in $H$ of the preimages
of the $T_v(Z)$ under localization by $C(Z)$.

`RegularSpaces.term` multiplies the stable descent factors `descentE` for

- the global quadruple $(G',M,A,\bigoplus_v Z_v)$ with subgroups
  `c.G'`, $H$ and $C(Z)$,
- the local quadruples $(Z_v,P_v,R_v,L_v)$ with subgroups $T_v(Z)$,
  `(c.place v).R` and `(c.place v).L`.

Each factor includes the complementarity test and the central index.
`RegularSpaces.coefficient` is the sum of these products over `upper`,
multiplied by `iLevi D F`. This is (4), with `iLevi` zero off elliptic data.

## Comparison

Assume `barredCentreOrder F` is nonzero. Supply the upper arrow $d$ of the
centre diagram, modeling $\widehat D$. If `descentPair` $D_{\mathbb R}$ is
bijective, require surjectivity of $d$, `c.vertical` and `c.diagonal` and
commutativity `c.Commutes d` as in `DescentKernels`.

When $D_{\mathbb R}$ is not bijective the coefficient vanishes. When it is
bijective, $D$ is elliptic and the coefficient is

$$\frac{d(D_{\mathbb R})}{|\ker d|}\prod_{v\in V}
 |\ker p_v|^{-1}|\ker q_v|^{-1},$$

where `descentPairVolume` supplies the numerator and $p_v,q_v$ are `first`
and `second` in the local centre diagram. Cardinalities use `Nat.card` with
zero for infinite groups and inverse zero equal to zero. The comparison does
not construct the geometric input, assert finiteness of these kernels, or
perform the subsequent summation against local stable distributions.
