# Two-block descent of twisted orbital integrals

`twoBlockTwistedOrbitalDescent` proves `TwoBlockTwistedOrbitalDescentStatement`
for cyclic extensions of nonarchimedean local fields. It specializes
Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
caractéristique non nulle*, Mém. SMF 124 (2011), II.4.5, formula (1), to the
two-block Levi and exact regular norms in the statement.

`cyclicNorm_leviEmbedding_eq_of_blockwise` assembles the exact block norms into
the ambient norm. `IsRegularSemisimple.baseChange` gives regularity of that norm
over the extension, and
`twistedRelativeParabolicDiscriminant_ne_zero_of_cyclicNorm` gives nonvanishing
of the relative discriminant \(D\). The proof takes the common fibre scalar to
be \(\lvert D\rvert_F^{-1/2}\). At each \(x=a^{-1}d\sigma(a)\) in the Levi
twisted class, `map_twistedRadicalFibre_of_twistedConj` supplies this scalar
times the half-modulus of \(x\) in the pushforward of the radical Haar measure.

`sigmaOrbitalIntegral_eq_constantTerm_of_radicalPushforward` then integrates the
fibres in Iwasawa coordinates. It uses the ambient and Levi quotient measures
compatible with the same centralizer Haar measure. The half-modulus in the
fibre pushforward is the one in the normalized twisted constant term. The
ambient compact contributes its Haar volume, which gives the stated formula
for an arbitrary ambient Haar measure. The source normalizes the ambient Haar
measure by \(\operatorname{vol}(\operatorname{GL}_n(\mathfrak o_E))=1\), where
the factor \(\mu_G(K)\) equals one.

The proof uses five helper modules, each with its own page:

- `Langlands.Analysis.Local.QuotientProductPushforward` passes a product
  pushforward formula for an ambient Haar measure to compatible quotient
  measures;
- `Langlands.BaseChange.TwistedOrbitalIwasawa` applies it to the Iwasawa
  decomposition \(G=MUK\) with an arbitrary ambient Haar measure;
- `Langlands.BaseChange.TwistedOrbitalFibreIntegration` defines the radical
  fibre map and proves the reduction to a radical pushforward formula;
- `Langlands.BaseChange.TwistedUpperRadicalLinear` linearizes the two-block
  radical and the fibre map and factors \(D\) into lower and upper
  nilradical determinants;
- `Langlands.BaseChange.TwistedUpperRadicalHaar` computes the pushforward of
  the radical Haar measure under the fibre map.
