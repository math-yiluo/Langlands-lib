# Rational charts of a regular stable toral class

`OrdinaryToralChart p X x` is a regular centralizer chart $R$ of $x$ over
$F$ equipped with a conjugating isomorphism $e$ from the pinned torus of
$p$ to $R.T$ over $K$. The tangent vector of the chart evaluates on
$\chi\circ e^{-1}$ as $X(\chi)$ for every pinned character $\chi$.
This packages the coordinate identities needed to compare two tori for
ordinary Lie transfer.

For $F$ of characteristic zero and $K$ an algebraic closure, `nonempty`
constructs this chart whenever $X$ is regular and $x$ belongs to its stable
toral class. `regularTorus_of_toral` supplies regularity and a maximal torus
representing the full centralizer. `elementCentralizerTangentFactor` lifts
$x$ to the Lie algebra of that torus. The chosen diagonalization of $x$
identifies the centralizer torus with the pinned one by
`regularToralStabilizer`. Inverting this identification and the conjugator
gives `IsConjugatingIso` in the transfer factor convention. The formula for
characters follows from `RegularChart.geometricPoint_iff`.

## Galois action

For any such chart with $K$ algebraically closed, `weyl_eval` gives for each
$\sigma\in\operatorname{Aut}_F(K)$ a Weyl group element $w$ satisfying

$$
\sigma(\chi\circ e^{-1}) = (w\sigma_p\chi)\circ e^{-1},\qquad
X(w\sigma_p\chi)=\sigma(X(\chi)),
$$

where $\sigma_p$ acts on the characters of the pinned torus. The argument
uses the normalizer calculation of `ConjugateToralChartProof` over the
chosen field $K$. Transporting $e$ by $\sigma$ and composing with its
inverse gives a normalizing point, hence an element of the Weyl group.
`descentTransport_inv_comp` gives the first equality. For the second,
`eval_galois` applies `characterValue_galoisRepresentation_untwist` to the
dual-number point extended from the chart over $F$. Acting on its
coefficients fixes that point, and taking the tangent coefficient gives
the desired equality.
