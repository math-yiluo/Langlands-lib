# The number of prescribed jet coefficients in any disc chart

The restriction in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6 imposes $rN$ conditions on one disc. Here $r$ is the rank and $N$ the truncation length. We count the coefficients in arbitrary compatible charts on $n$ geometric discs and make the degree choice uniform.

## Independence of the coordinates

`disc_card_eq` compares two trivializations of the same bundle over the same disc. Composing their isomorphisms respects the projection to the disc. By full faithfulness of the affine spectrum this gives an isomorphism of the polynomial algebras over the power series ring. The power series ring is a domain, so the transcendence degree over it counts the variables. This proves equality of the two finite cardinalities.

For `CameralChartData.disc_card`, transport the characteristic bound to the root datum of the twist and to the algebraically closed field of the disc. Polynomiality gives invariant generators. Choose a line frame and a torsor section on the disc. The toral chart constructed by `toralDisc` in these frames has as many coordinates as the rank of the character lattice. The preceding comparison proves the same count for the given chart.

## Uniform degree choice

`jetCost` is $n(rN)$. When $n$ is positive, `jetCost_eq` applies the cardinality formula at the first disc, since the coordinate index is common to all discs. When $n$ vanishes both counts are zero regardless of the coordinate index. `uniformLeviThreshold` increases the degree threshold from `leviThreshold` to at least $n(rN)+1$. This gives both surjectivity and a section in the specified open under the Levi and contact covering hypothesis for $N\geq 2$. The threshold depends on the fixed cameral data and the two integers, independently of the twist and of all jet coordinates.
