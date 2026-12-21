# Opposite induction between terminal quotients

AGIKMS, Appendix B, Theorem B.2.3(5) motivates a comparison with induction
from the opposite parabolic. Here the connected formula is an explicit
hypothesis `RationalAubertOppositeInductionStatement`. We derive its form
for the terminal quotients used in the index-two construction.

Let $P$ be `OppositeParabolicData` for a rational realization $R$ of $G$,
and let $e:M\to Z$ be a topological group isomorphism from its Levi to
the group used for coefficients. Write $p=e^*$ for pullback, $I,J$ for
the given and opposite normalized inductions, and $C,B$ for parabolic
families matching the ambient and Levi charts. On finite-length $A$ of
$Z$ for which $I(pA)$ has rank $t$ and $A$ has rank $l$,
`terminalOppositeTerminal` gives the natural isomorphism
$$
C_{r-t}^{\mathrm{term}}(I(pA)) \simeq J(p(B_{s-l}^{\mathrm{term}}(A))).
$$
Here $r,s$ count the simple roots of the two charts, respectively, and
the degree differences use natural subtraction. Both rank tests are
explicit in `twoRanks`.

`leviChart` uses the standard Levi scheme with its induced torus and
cocharacter. `realizeLevi` composes its rational point identification
with the given Levi identification and $e$. The equality
`realizeLevi_functor` follows by factoring these pullbacks in reverse
order and using the chart's root order throughout. Inserting the counit
of the pullback equivalence gives `leviTransport`. The connected formula
applies to $pA$ since pullback preserves finite length. Composing with
the transport and with `Matches.rankIso` on $I(pA)$ gives
`terminalOpposite`, which needs only the ambient rank and retains the
rational Levi dual in the target. Restricting further to `twoRanks` and
using the inverse Levi rank isomorphism gives the displayed formula.
