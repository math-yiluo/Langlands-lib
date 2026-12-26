# Fixed archimedean matching tests under central translation

`Chart K` records the data in `Transfer.Archimedean.Matches` over a real or complex field, including the two particular matching tests $f,g$. `Local Z K` adds two central homomorphisms $z,w$ from the parameter group $Z$, aligned measures, and a character $a$ satisfying `ArchIntegrals.Central.Compatible` at every parameter. Thus translation carries strong rows and their norm loci to the corresponding rows and loci and multiplies the non-discriminant factor by $a$. All of this is input at the local level.

A `Local.Row` retains the strongly ambient-regular row and both sets of representatives. `source` evaluates the transfer sum on the forward pullback of $f$ by $z(x)$. `target` evaluates the stable orbital integral on the forward pullback of $g$ by $w(x)$, with no rescaling of the test. Write their values as $S(r,x)$ and $T(r,x)$. By `Transfer.Archimedean.centralTranslation`,

$$T(r,x)=a(x) S(r,x).$$

Moving the row $r$ by $x$ moves both sets of representatives. The formula `Compatible.transferSum_pull` applied to the test already pulled back by $z(y)$ gives

$$S(xr,y)=a(x) S(r,yx).$$

This order follows from the forward pullbacks. The test pair is fixed throughout.

For a finite family with $Z$ the actual adelic `positiveTwistedCentre θ`, the fields and local groups may vary with the index. `translated_product` and `source_product_move` prove the two identities for the corresponding products with multiplier $\prod_i a_i$. `MatchesProducts` asks for equality of the two products for all rows and all parameters. By `matchesProducts_iff` this holds exactly if the multiplier is trivial or all source products at the identity vanish. In the latter case moving the rows gives vanishing everywhere. Conversely, a nonzero product at the identity yields a nonzero product at each $x$ by moving the rows by $x^{-1}$. Cancelling this product forces the multiplier at $x$ to be one.

For connected reductive $G$, `matchesProducts_of_exponent` and `matchesProducts_iff_deriv` apply the two criteria from `ArchCentralCancellation`. A uniform finite exponent of the product suffices. In the presence of a nonzero product at the identity and derivatives on a logarithmic spanning set, vanishing of their sums is necessary and sufficient. These are statements about finite products on strong rows. They do not assert that a given global normalization supplies the local inputs or that matching extends to singular conorms.
