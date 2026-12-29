# Schwartz representatives after the height change

`Twisted.twistedSchwartz` applies `TwistedLatticeStatement` to the given
source and Levi torus, using `ProjectedLatticeStatement` and
`ReductiveRationalPointDensityStatement`. This gives a full lattice
$\Lambda$ and an additive equivalence $e$ taking each normalized source
height to the projected height of the same rational point. With
`QuotientStatement`, the existence clause of `Epsilon.HeightChangeStatement`
gives a change of tests and classes over $e$.

## Transport of the comparison

Fix **any** such change $T$ and write $P$ for `T.classes` as a linear map.
The lemma `projectedSpectrum` starts with `Epsilon.Realizes` for the
original `Twisted.epsilon` and comparison $\theta_O-\theta_E$. The second
clause of the height change hypothesis gives the realization for
$P\circ\epsilon$ in the projected chart. The compact orbital quotient
stays fixed, so the compact linear forms and the geometric defect
$I^{\mathcal E}-I$ are unchanged. By linearity,

$$
P\circ(\theta_O-\theta_E)=P\circ\theta_O-P\circ\theta_E.
$$

This is the order of the comparison in `WeightedDifference`, obtained
by moving the lower term in the difference of the compact links to the
other side. The two map arguments to the difference clause of
`EpsilonSchwartz.RealizedStatement` are arbitrary. The proof supplies
the transported ordinary map first and the transported endoscopic map
second.

## Spectral hypotheses and representative

Fix the coroot vectors, the family $\pi$ of linear forms on compact
classes, and an admissible test $f$ in `tests t B.P.value`. Assume
`HasSpectrum` for **both** $P(\theta_O f)$ and $P(\theta_E f)$ with
these same data. This requires rapid decrease of the height coefficients
and a spectral series equal on the imaginary torus to the restriction
of a coroot-rational function for each form in $\pi$.

Apply the difference clause to $\pi$. It yields both properties for
$P(\epsilon f)$ for $\pi$ and for $W=\operatorname{span}_{\mathbb C}\pi$.
Apply the representative clause to $W$ using the latter conclusion.
It gives a test $\psi$ of class $P(\epsilon f)$, bi-invariant under a
compact open subgroup, with regular orbital values $I^{\mathcal E}-I$
on `L.L.regular` at $f$. Its coefficients for the pulled-back forms in
$W$ decrease rapidly, and their series have the stated rational
extensions. To cover a specified family of tempered forms one needs
those forms to lie in $W$.

Choose $\varphi$ in the original chart with `T.test φ = ψ` by
surjectivity. Then `T.classOf` gives
$P([\varphi])=[\psi]=P(\epsilon f)$, and injectivity gives
$[\varphi]=\epsilon f$. The tests have the same underlying function
by `T.val`. The spectral assertions use its projected height coordinates.
