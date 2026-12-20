# Character transport on completed torus twists

`Langlands.Ngo.Counting.completedTorusWeights` proves
[`CompletedTorusWeightsStatement`](CompletedTorusWeights.md). It gives the
complex character calculation for the cohomology comparison and induced
weight in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Lemma 8.2.4 and Proposition 8.2.5 (printed pp. 143–144), using the component
formula of Lemma 3.9.4 (p. 51). The inverse parameter below comes from
comparing the Library's cup convention with geometric Frobenius. The
orbital integral and volume in Proposition 8.2.5 lie outside this calculation.

## The two class maps

For the torus $T$ and smooth integral model $M$ with geometrically
connected fibres, put $P=T(L)/M(\mathcal O_L)$, where $L$ is the completed
maximal unramified extension. Let $s$ act by geometric Frobenius and put
$B=P/(s-1)P$. Write $Y$ for the cocharacter lattice and $\Gamma$ for the
absolute Galois group of $F$. The theorem
[`completedTorusComparison`](CompletedTorusComparisonProof.md) supplies
$$
 b:H^1(F,T)\simeq B_{\rm tors},\qquad
 c:B\simeq Y_\Gamma,\qquad
 c_t:B_{\rm tors}\simeq (Y_\Gamma)_{\rm tors}.
$$
Here $b$ evaluates at the chosen lift of geometric Frobenius and $c_t$
agrees with $c$ under the torsion inclusions. The helper `completedCharacters`
keeps the same map on unramified points and the same projection through
the neutral model. Its Kottwitz formula and the formula for $c$ on
representatives give the hypotheses of
[`geometricTorusClass`](../../Endoscopy/Weighted/GeometricTorusClassProof.md).
For every cup-normalized class map $d$ this gives, in multiplicative notation,
$$
 c_t(b(y))=d(y)^{-1},\qquad
 \bar\eta(c_t(b(y)))=\overline{\eta^{-1}}(d(y)),
$$
where the bar denotes descent of a fixed dual character to $Y_\Gamma$.

## The inverse parameter and extension

`compareCharacters` takes the unique $d$ from
[`torusDuality`](../../Endoscopy/LocalDuality/TorusDualityProof.md).
By `IsTorusClassMap`, $\bar\kappa(d(y))$ is the value of the local pairing
specified by the evaluation cup. Write any torsion twist as $t=b(y)$ and
apply the second identity with $\eta=\kappa^{-1}$. The two inversions cancel,
giving
$$
 \overline{\kappa^{-1}}(c(t))=\bar\kappa(d(b^{-1}(t))).
$$
Extensionality turns this calculation into equality of characters on
$B_{\rm tors}$. Uniqueness of $d$ already follows from its cup normalization.

Given $\chi:H^1(F,T)\to\mathbb C^\times$, apply
[`torsionRestriction_surjective`](../../Endoscopy/LocalDuality/ComponentsProof.md)
to $\chi\circ d^{-1}$. The finite generation hypothesis on $Y$ comes from
`cocharacter_finite_locallyConstant`. This gives a fixed parameter $\kappa$
whose descent restricts to $\chi\circ d^{-1}$. Substitution in the preceding
formula shows that $\overline{\kappa^{-1}}\circ c$ on all of $B$ restricts
to $\chi\circ b^{-1}$ on torsion. The uniqueness claim concerns only $d$.
