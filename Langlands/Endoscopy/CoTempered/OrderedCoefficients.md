# Regularity in chosen Levi coordinates

`OrderedCoefficientsStatement` is an internal reduction of the connected
operator comparison in `OrderedConnected`. It isolates the input from
regular families in the application of AGIKMS Proposition B.3.2.

Fix a rational realization `E` over a nonarchimedean local field. In the
finite-length category `OrderedConnected.FinRep` the statement gives two
facts independent of parabolic induction.

* Every object has complex rank at most $\aleph_0$.
* If `Y` and `B` satisfy `E.IsAubertDual`, then both are irreducible.
  For isomorphisms $X\simeq Y$ and $A\simeq B$, the pair $(X,A)$ satisfies
  the same signed Aubert relation.

Now assume the group is locally compact and nonarchimedean. Fix
`C : Models E W V`, the rational opposite-induction comparison `h`, and
endomorphisms $R$ of $W$ and $A$ of $V$. Write $I,J$ for induction and
opposite induction, $D,D_L$ for the Aubert actions, and $N$ for the
comparison $DI\simeq JD_L$. The model contains a signed Levi pair
$(Y,\tau)$ and identifications $b:W\simeq IY$ and $\mu:V\simeq J\tau$.

The assertion `C.Regular h R A` is equivalent to nonvanishing of both
endomorphisms together with the existence of `Coordinates C` satisfying
`Test C h R A`. The coordinates give objects $X,\tau_w,Y_t$ and maps

$$
a:Y_t\simeq IX,\qquad f:X\simeq Y,\qquad f':\tau_w\simeq\tau,\qquad
u:D_L X\simeq\tau_w,\qquad v:D_L Y\simeq\tau .
$$

These are isomorphisms, with no prescribed normalization of $u,v$. Put
$e=b^{-1} I(f) a$, $\beta=\mu^{-1}J(v)N_Y D(b)$ and
$\alpha=J(u)N_X D(a)$, composing from right to left. The test concerns
the following two maps from $V$ to $J\tau_w$.

$$
\alpha D(e^{-1}R)\beta^{-1},\qquad J((f')^{-1})\mu A.
$$

`Varies` asks for a common pair of representation families on their
source and target spaces with the prescribed actions at zero. Both
representations must be irreducible simultaneously at parameters
accumulating at zero in the punctured neighborhood. The two maps must
be the values at zero of families intertwining near zero and weakly
continuous there against every algebraic linear functional.

The reduction uses finite-length admissibility on rational points for
the rank bounds, transport of the signed class relation for the second
Levi pair, and Schur's lemma for changing the two dual identifications.
The construction of the extensions, the families and their nonvanishing
remains a separate input.
