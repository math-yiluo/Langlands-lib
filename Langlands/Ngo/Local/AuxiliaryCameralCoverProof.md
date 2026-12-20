# Comparing the two cameral covers

`Langlands.Ngo.Local.auxiliaryCameralCover` proves the cover comparison
for the map of bases in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.9, pp. 51–52. The proof uses the auxiliary character lattice
\(Q\oplus X\), with \(Q\) the root lattice in \(X\). On polynomials the
map is induced by \((q,x)\mapsto q+x\), and `auxiliaryBase` is its
restriction to Weyl invariants.

The simple indices of the two data agree. Restricting the simple-root
expansion of any auxiliary root gives an expansion of the original root
with exactly the same coefficients. Thus the heights agree, as do their
bounds in `GoodCharacteristic`. Restriction sends each factor of the
auxiliary discriminant to the corresponding original factor.

Assume good characteristic for the cover ring comparison. For an arbitrary
test algebra \(A\), put the \(A\) factor first in each tensor product.
The homomorphism of the resulting \(A\)-algebras acts by polynomial
restriction on the other factor. The lattice section \(x\mapsto(0,x)\)
induces a section on polynomial rings, which proves surjectivity on
pure tensors and hence on the whole tensor product. By `toralCoverFree`
the two modules have bases indexed by finite sets whose sizes are the
orders of the two Weyl groups. The Weyl equivalence identifies these
sizes. A linear equivalence therefore exists, so the surjective map is
bijective by `OrzechProperty.bijective_of_surjective_of_injective`.
Commuting the factors back yields the stated isomorphism on cover rings.

The monodromy comparison needs no characteristic bound. Precomposition
of a chosen free generic lift with polynomial restriction
gives a lift over the composed arc by the definition of `auxiliaryBase`.
Weyl equivariance shows that transporting the original monodromy gives
the required Galois action on this new lift. Any other Weyl element
giving that action pulls back under `weylEquiv` to one on the original
lift, since polynomial restriction is surjective. Uniqueness in
`HasFreeOrbit` gives the result.
