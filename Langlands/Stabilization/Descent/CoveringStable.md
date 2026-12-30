# Stable unipotent coefficients under a covering

`CoveringStableStatement` is the conditional induction of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, Proposition VII.4.6 and (1)–(3), pp. 809–811. For a pair of identity expansions and the pullback $p=\iota_{G_\star,G}$ on invariant test quotients, `Pair.Compared` says

$$
 \tau'(G)^{-1}SA^G_{\rm unip}(V)
 =\tau'(G_\star)^{-1}p^*SA^{G_\star}_{\rm unip}(V).
$$

The scalar `t` represents $\tau'(G)=\tau(G)/\operatorname{covol}(\mathcal A_{G,\mathbb Z})$ as in VII.4.1, pp. 795–796. Both inverse factors follow the proposition and (1) on p. 809. The last display of the proof on p. 811 prints $\tau'(G)$ on the left. The preceding computation applies VII.4.3 to the inverse multiple in (1), which retains the inverse on that side. `Pair.OnStable` states the same equality on stable quotients using the chosen lifts, given stability of the upstairs distribution and a map on stable quotients commuting with projection.

## Recursive terms

Each `Node` marks the identity in a quasi-split inner [parameter recursion](ParameterCoefficients.md). For $j$ in its proper family, $T_j$ is the transfer determined by the matching rows and $L_j$ evaluates the lower stable distribution on a lift. Its weight $i_j$ is `mwCoefficient` on that term. [The singleton identity fibre](DescentIdentity.md) gives the expansion in VII.4.6(1), before multiplication by $\tau'(G)^{-1}$,

$$
 SA_G(f)= A_G(f)-\sum_j i_j L_j(T_j f).
$$

`Family` indexes pairs closed under the auxiliary comparisons. `Auxiliary` supplies the central-character realizations of the two $L_j$ as on pp. 809–810, the commuting square for transfers in VII.4.5(3), p. 808, and the input to [VII.4.5(4)](CoveringEndoscopic.md). In particular the modified numbers of the two auxiliary groups use a common torus factor. The weight identity uses the [ordinary coefficient comparison](../Coefficient/Ordinary.md). The auxiliary group has the simply connected dimension of the proper child, so induction proceeds by the dimension of the downstairs simply connected group. No stable comparison for a child is included in the data.

## Outside levels and projection

`Levels` includes a factorization $G(\mathbb A)=RBHK$ for a sufficiently large set $S$, where the four factors represent rational points, points at $V$, points at $S\setminus V$ and the outside compact. Inversion labels representatives of $N\backslash H$ by $H/N$. `A` enumerates these labels. `Change` identifies the invariant and lower stable test spaces for the conjugate compact. It requires independence of stable forms and of the weights, allowing the invariant coefficient and the transfers to change. The action at $V$ fixes $pf$. The transformation laws and character kernels are the hypotheses of [the character average](CoveringCharacterAverage.md), with

$$
 T_{d,h}=\omega_d(h)^{-1}T_{d,1},\qquad
 |A|^{-1}\sum_{a\in A} L_d(T_{d,r(a)}pf)
 =\mathbf 1_{\omega_d=1} L_d(T_{d,1}pf).
$$

Here $r(a)$ uses the given enumeration. `matchData` identifies exactly the selected indices with the downstairs proper data, as in VII.4.5(2), p. 807. The induction and the weight identity transform the normalized proper sum into the selected upstairs sum times $\tau'(G_\star)^{-1}$, as in VII.4.6(2).

At each pair `Levels.Realized` requires a [Levi expansion](CoveringUnipotent.md) at the trivial inside and outside characters, including the local test charts, both geometric expansions, [quotient measures and kernel asymptotics](CoveringTrace.md) and [paired splitting on generators](CoveringSplitting.md) with the [relative measure data](CoveringLeviRatio.md) of VII.4.3–4, pp. 799–806. Thus the ordinary term becomes $\tau'(G_\star)^{-1}|A|^{-1}\sum_a A_{G_\star,r(a)}(pf)$. The existence of these realizations, the independence of stable forms from the compacts, the auxiliary identifications, the character laws and the correspondence are inputs. The statement does not construct a covering or establish stability independently.
