# Inducing characters from the diagonal power section

`kpSectionCellCoordinate` uses the central homomorphism
`kpTorusPowerSection` on a tuple with $\varpi$ in position $i$ and units
$1$ elsewhere. Its projection is the diagonal with $\varpi^n$ in that
position. This construction adapts `KPCoveredCellInducing` to the exponents
of `KPSectionCellLattice` and works in even as well as odd degree.

Assume the nonarchimedean local field and tame degree hypotheses of
`kpSectionCellExponents`, with the diagonal formula for the cocycle,
the cell subgroup inside the base of the splitting and $\varpi$ of
multiplicative valuation below one. Let $X$ be an admissible smooth
genuine representation for a faithful coefficient character and $z$ a
section test exponent.

* `exists_kpSectionCellInducing` produces an irreducible genuine
  subrepresentation of the normalized Borel Jacquet module of $X$. It
  has nonzero `kpCoveredCellLevel` invariants, and the section coordinates
  act by the respective entries of $z$.
* If $X$ is irreducible, `exists_kpSectionCellEmbedding` embeds $X$ into
  the normalized principal series of a torus datum with those fixed vectors
  and those values of the central character.

Contraction gives finite dimensionality at the specified level. A joint
central eigenvector exists there by `exists_kpCentralEigenvector`. Transport
it from coinvariants to trivial-character localization. The normalization
preserves the level condition since the modulus is trivial on the compact
intersection. On each section coordinate the inverse half modulus is
exactly the lattice scale, by projection and `kpParabolicTriple_modulus`.
Finiteness of the torus modulo its centre allows `exists_kpIrreducibleFixed`
to extract an irreducible subrepresentation, which inherits genuineness.
The torus model equivalence then transports the fixed vector and central
values. Borel adjunction supplies a nonzero morphism into the principal
series, injective by irreducibility of $X$.
