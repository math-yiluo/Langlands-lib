# Taking a radius in the endoscopic trace identity

This comparison uses Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.7–8, pp. 1215–1217, and
X.8.1 (2), p. 1241, in the grouping used by Arthur, *The endoscopic
classification of representations*, §3.2, (3.2.3).

Let $B$ be an `AdelicEndoscopicFamily` with its spectral inputs.
At an admissible level $V$ take a test $f$ with the outside unit and a
family $g$ matching it in `TransferTests.IsMatch` for $j\in B.E(V)$.
`PreservesSize` requires that the normalized destination of every
infinitesimal character occurring with nonzero stable coefficient have
the same imaginary size as that character. This hypothesis includes
the choice of compatible norms and the effect of the auxiliary twist.

`HeckeSizeStatement` assumes the radius decomposition, unit and level
summation, transfer realization and discrete decomposition statements.
It asserts first that the radius $t$ piece of the transferred row for
each active $j$ equals the radius $t$ stable trace on $g_j$. Consequently
the piece of `B.coefficients` is
$$
  \sum_{j\in B.E(V)} i(\widetilde G,G'_j)
      \sum_{\|\operatorname{Im}\nu'\|=t}
        \operatorname{tr} \pi^{G'_j}_{\nu',\mathrm{st}}(g_j).
$$
The weights are the Mœglin–Waldspurger coefficients of `B.globalData`.

For a semi-finite family $d$, `AtPairs B d V` requires equality of
the normalized coefficients of each part of $d$ with `B.atPair`,
including vanishing on both sides away from the relevant labels.
For a full family this is the pair input from X.8.1 (2) together
with that support assertion. Under this input the same formula gives
the piece of $d$. Independently, taking a piece of `stableCoefficients`
subtracts the displayed sum from the piece of $d$. With the proper
family this is the operation in X.5.8. Neither use requires a choice
of matching representatives outside the active set to affect the sum.
