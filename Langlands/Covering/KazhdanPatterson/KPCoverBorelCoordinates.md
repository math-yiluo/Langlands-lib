# Character coordinates for the Kazhdan–Patterson Borel

`kpBorelIndex_val` identifies the singleton block index with the empty set of
simple roots. Each coordinate belongs to its own block, so every adjacent pair
crosses a block boundary.

`characterCoordEquiv_restrict_kpBorel` computes the restriction of a singleton
block determinant on every test scheme. The image of a torus point in the
ambient general linear group is its diagonal matrix. The determinant of the
one-by-one block at position `j` is the diagonal entry at `j`. This is the
character with exponent vector `Pi.single j 1`.

`kpBorelCharacterEquiv` uses injectivity of character restriction to the Levi
and to the central maximal split torus of the minimal Levi. It obtains
surjectivity by taking integer combinations of the singleton determinants.
The pullback of the coordinate basis is therefore the basis of singleton
determinants. Extending scalars to `ℂ` gives `kpBorelParameterEquiv`, whose
underlying map is `kpBorelParameter`.

The full complexified character space is the number-field parameter space
of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§§2.1–2.2, pp. 190–191. For the Borel twist of a fixed quasicharacter in
Kazhdan–Patterson, *Metaplectic forms*, §II.1, pp. 108–109, the parameter
runs over the complex span of the roots. The root and root-lattice descriptions
on pp. 39 and 57 identify this span with the exponents satisfying
\(\sum_i \nu_i=0\). For positive rank the common-coordinate vector
\((z,\ldots,z)\) in the full parameter space gives the additional
determinant-norm twist \(|\det|_{\mathbb A}^{z}\) by
`heightPower_kpBorelParameter`.
