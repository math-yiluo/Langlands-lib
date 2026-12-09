# The Weyl integral on one Levi slope region

The product of the Weyl maps on the blocks can be written with separate quotient
and torus variables. The torus variable lies in the product of the regular
block tori, restricted to tuples whose Levi point is in the ambient-regular
slope chamber. The density is the product of the absolute block discriminants.

`compactJacquetLeviWeylIntegral` applies to a torus region and a regular
Levi element whose ambient centralizer is the torus of that region. The block
centralizers of the element determine the Weyl coordinates. Each block has
sigma-finite group, quotient and torus measures satisfying its local Weyl
pushforward identities. For a complex function integrable on the region for
the product group measure, the inner quotient integral exists for almost
every torus tuple in the chamber. The inner integral multiplied by the
discriminant and divided by the Levi Weyl order is integrable. Its integral is
the original region integral, and its integral of the absolute value is
bounded by the region integral of the absolute value of the function.

The proof uses the measurable equivalence that moves the quotient and torus
coordinates of each block into separate tuples. Measure equality on rectangles
shows that this reordering preserves product measures. Equality on rectangles
and finite-product Tonelli show that the product of the block densities is the
density on the reordered product. `CompactJacquetLeviSlopeChart` identifies the
region restriction as a restriction on the torus tuple. The block local
pushforwards then give the region measure times the product of the block Weyl
orders, which is the Levi Weyl order. Bochner Fubini with the positive
discriminant density gives the iterated integral and the norm bound. Dividing
by the Levi Weyl order accounts for the multiplicity in the pushforward.

The contracting chamber \(M_c^+\) and the decomposition of the ambient
regular locus by its saturations come from Laurent Clozel, *The fundamental
lemma for stable base change*, Duke Mathematical Journal 61 (1990), §2.1,
pp. 259–262. The formula here refines one Levi chamber by its torus regions
using the ordinary block Weyl pushforwards and Bochner Fubini.
