# Pairings from invertible tensor contractions

A tensor in `M ⊗ N` contracts a functional on `M` against its first factor.
When this contraction is bijective and `L` identifies `N` with `M`,
`inverseTensorPairing` transports to `N` by `L⁻¹` and applies the inverse
contraction. This gives a perfect bilinear form on `M`.

Interchanging the tensor factors exchanges the two functional evaluations.
Thus a tensor on `M ⊗ M` negated by interchange induces a skew inverse
pairing. The tensor identity for two endomorphisms gives an intertwining
identity for one endomorphism and the transpose of the other. Composing
with the inverse contraction turns it into adjunction. These calculations
are the linear algebra of the Poincaré tensor in Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision,
printed p. 156.

`inverseTensorDuality_natural` uses the same contraction identity for two
linear equivalences and identifies the pairing evaluations after transport.
