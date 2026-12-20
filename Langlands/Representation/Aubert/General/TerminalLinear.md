# Linear transport on the Aubert complex

In `Langlands.Aubert.General.Complex`, `terminalTransport` takes two
isomorphisms $a:T_k A\simeq X$ and $b:T_k B\simeq Y$ from the actual
terminal quotients in [Naturality](Naturality.md). It is the complex linear
map from intertwiners $A\to B$ to intertwiners $X\to Y$ sending $f$ to
$b\circ T_k(f)\circ a^{-1}$. The direction agrees with the covariant
transport of operators in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, v3, Appendix B, §§B.1–3,
printed pp. 157–159, especially Definition B.2.2, Theorem B.2.3(1)
and the use of (5) in §B.3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The linearity assertion is derived from the maps defining this construction.

The group is locally compact and nonarchimedean. The finite ordered index
set parametrizes removed roots. The family consists of semidirect
decompositions with closed unimodular radicals, decreasing parabolics
and increasing radicals. At support size $t$ the degree to use is
$k=|S|-t$ for the set $S$ of simple roots. The construction here works
at every $k$, without a support or length hypothesis. For group universe
`uG`, index universe `uI` and carrier parameter `uV`, the input and output
carriers respectively have universes `max uG uV` and `max uI uG uV`.
In particular when `uI = uG = u` and `uV = max (u+1) v`, both are
`max (u+1) v`.

The proof of linearity uses the actual maps in [Parabolic](Parabolic.md).
Normalized induction acts by postcomposition and has the additive instance
of `InductionColimits`. For normalized Jacquet restriction a class has a
representative $v$, and $[v]\mapsto[f(v)]$ respects sums and scalars by
linearity of the quotient projection. The composite inherits both laws.
In each degree, equality of morphisms is checked on every coordinate.
For the terminal quotient, take a representative by surjectivity of the
projection and apply its linearity to the equality in that degree. This
gives `degreeFunctor_additive`, `degreeFunctor_linear`,
`terminalFunctor_additive` and `terminalFunctor_linear`. Composition at
either end is linear, giving the stated transport. The isomorphisms are
inputs here. Exactness and the existence of opposite induction comparisons
are separate assertions.
