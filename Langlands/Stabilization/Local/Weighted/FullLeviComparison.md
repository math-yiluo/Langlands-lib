# Endoscopic coordinates for the whole group as Levi

`LocalWeightedDatum` couples a matrix endoscopic datum to its chosen
auxiliary stable space and matching in a p-adic source chart. Its `entry`
uses the matching rows and transfer on the quotient for the weighted sums.
The association between the matrix realization and the matching is supplied
as data. Only ellipticity and the relative center index of the matrix datum
enter the diagonal calculation.

In Mœglin–Waldspurger II.1.6 with $\tilde M=\tilde G$ the ordinary
functional is evaluation on an invariant orbital class. `fullLeviJ` pulls
it back to compact test functions. The difference in II.1.10(8) then has
empty correction set, as used in `fullLeviStable`. For a single elliptic
datum at the full Levi, the sum of II.1.12 contains that same datum once.
`fullLeviTerm` applies `endoscopicWeighted` to this singleton and uses
evaluation on the stable quotient for its stable integral.
