# Cyclotomic coefficient fields in rational Witt vectors

`VirtualWitt.RootGenerator` records a primitive root of unity generating a
finite extension of the p-adics as an algebra, with arithmetic Frobenius
acting on that root by the p-th power. This supplies coefficient data for
the rational Dieudonné comparison.

For order `m` prime to `p`, `ofRootGenerator` first chooses a primitive
`m`-th root in the algebraically closed residue field. Its Teichmüller lift
remains primitive by injectivity, and Witt Frobenius raises the lift to the
p-th power by naturality. Thus `X^m - 1` splits in the Witt fraction field.
The given extension is a splitting field of this polynomial and hence embeds
in the Witt fraction field. The generator maps to a power of the lifted
root, which proves equivariance on the generator. Witt Frobenius fixes the
p-adic scalars, so equivariance follows on the whole extension. The cyclic
descent theorem `ofEquivariant` identifies the image with the periodic scalars.
