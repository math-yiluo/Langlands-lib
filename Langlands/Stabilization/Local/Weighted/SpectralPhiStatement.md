# Determining the proper Levi classes by their Fourier coefficients

`SpectralPhiLaws` specializes the spectral description of the map in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198. It uses Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §6.4, pp. 132–137, in particular
the proposition on p. 134, the level assertion on p. 135 and formulas
(9) and (10) on pp. 136–137.

Over a nonarchimedean local field of characteristic zero every source
with connected reductive group admits lattice coordinates with
probability Haar measure on the imaginary torus. This part is
independent of the character identities.

The remaining conclusions use three results of the local spectral
theory in `WeightedPadic` as explicit premises. They are
`PaleyWienerRealizationStatement` for localization,
`WeightedCharacterPhiStatement` for gluing and orbital evaluation, and
`HeightCoordinatesStatement` for returning to the original chart.
For a `LeviSpectrum` satisfying `Conditions` there is a linear map
$T$ on compact ambient tests. For each $f$, the unique almost compact
Levi class $q$ satisfying the coefficient equations `Matches f q` is
$Tf$. Tests at a common compact open level have output representatives
at a common compact open level. At each regular Levi orbit $j$,

$$
 O_j(T(f\,(b\circ\tilde H_X)))=
 b\bigl(\operatorname{leviHeight}(\tilde H_Y(j))\bigr)\,O_j(Tf).
$$

This is the proper Levi map's contribution to the multiplier rule of
MW II.1.7(1), p. 198.

For `InvariantInputs` whose proper Levi maps satisfy the same
coefficient equations, `MeasuredAgreement` of $U$ with the invariant
integral on geometric distributions is equivalent to

$$
 U(R,[f])=J(R,f)-\sum_{\tilde Y\ne\tilde X}
 I_{\tilde M}^{\tilde Y}(R,q_{\tilde Y})
$$

for every geometric $R$, compact $f$ and family of matching classes
$q_{\tilde Y}$. The formula uses fixed source measures. Agreement
uses the dual Haar line of the source Levi and the Haar line of the
ambient test space. The spectral characterization does not construct
the tempered representations or verify their analytic hypotheses.
The geometric $J$, lower rows and descent to the invariant quotient
are those of the given invariant recursion.
