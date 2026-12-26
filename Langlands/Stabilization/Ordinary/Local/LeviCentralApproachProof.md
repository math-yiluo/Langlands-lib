# Proof of central approximation at every place

`leviCentralApproach` uses `leviRegularShift` on the chosen component $M$.
It gives a central cocharacter $\psi$ so that $\psi(t)x$ remains strongly
regular in $M$ and is ambient-regular outside a finite exceptional set.

Parametrize the rational points of $\mathbb G_m$ continuously by scalar
units using `Gm.continuous_affinePointsEquiv_symm_rational`. The map on
points induced by $\psi$ is continuous in the evaluation topology. Group
multiplication and continuity of the parameter on the regular subtype show
that the two neighborhood constraints cut out a neighborhood of $1$ in
$F_v^\times$.

This neighborhood is infinite. The units embed openly into the field,
which has no isolated points. As in the module
`Langlands.Global.AdelicProjectiveRationalDensityProof`,
for a finite place one uses the nontrivial norm from the valuation, and for
an infinite place the embedding into $\mathbb C$ shows that $2$ has norm
greater than one. The parametrization is injective, so the preimage of the
exceptional set is finite and an admissible unit exists.

Finally `centralAfterExtension` pulls back membership in the scheme centre
along a change of base, using `center_baseChange`. This supplies the required
commutation after extension to the algebraic closure as well as the original
commutation on rational points.
