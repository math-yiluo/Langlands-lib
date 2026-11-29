# Local Haar pushforwards for division units

Let `F` be a characteristic-zero nonarchimedean local field and `D` a
finite-dimensional central division algebra with its `F`-module topology.
On the regular points of a maximal torus `T` in `Dˣ`,
`DivisionWeylTorus.discriminantWeight` is the residue-normalized absolute
Weyl discriminant. The matched centralizer homeomorphism identifies the
regular points and their discriminants, so the weight on the division torus
is locally constant by the split result. Its positivity follows from the
invertible division Weyl differential.

Choose Haar measures on `Dˣ` and `T` that are invariant under both left and
right multiplication, with a compatible quotient measure on `T \ Dˣ`.
`DivisionWeylTorus.weightedOrbitMeasure` multiplies the product of the
quotient measure and the restriction of torus Haar measure to the regular
points by the discriminant weight. Near each point of this product domain,
there is an open branch on which the Weyl map is an open embedding. Its
pushforward of the weighted branch measure is the ambient Haar measure
restricted to the branch image.

The proof equips `D` with the finite algebra norm inducing its given topology
and applies the nonarchimedean Weyl chart. The determinant of its differential
is the division discriminant. The inverse absolute determinant in the
unweighted pushforward cancels the discriminant, which is constant on the
chosen torus neighborhood. Restricting the source to the regular points gives
the stated local identity.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), A.3, printed pp. 55–56, gives the ordinary Weyl integration
formula. The branch pushforward implements its local change of variables
before counting the fibers of the Weyl map.
