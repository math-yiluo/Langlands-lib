# The degree-two Kummer class of a line bundle

`Langlands.Geometry.ProEtaleChernStatement` concerns the class with coefficients
in the inverse limit of the sheaves of ℓ-power roots of unity. This is an
intermediate construction for the hyperplane class used in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.5, proof of Proposition 7.5.1,
p. 122.

For a scheme $X$ take the short complex `ProEtaleKummer.sequence X ℓ`. Its
terms are the inverse limit of the roots, the inverse limit of the units
under ℓth power, and the units. The definition `ProEtaleChern.chern` takes
an explicit proof of short exactness. The case of positive ℓ invertible on
$X$ is the one addressed by `ProEtaleKummerStatement`.

For $L$ in the Picard group of $X$, take `SpTowerClasses.lineBundleEtaleClass`,
the degree-one class of $L$ transported to the pro-étale site. Compose with
the shifted connecting morphism of the above short exact sequence, using
`SpTowerClasses.kummerComposite` to identify the successive shifts with
shift by two. This gives an arrow from the constant integer sheaf in degree
zero to the sheaf of compatible roots shifted by two, in the derived category
of pro-étale abelian sheaves.

The statement asserts additivity under tensor product and naturality along
any morphism $g:X\to Y$ for which the two short exactness proofs are given.
The comparison at the source is the canonical map on constant integers. At
the target the equality holds for any map from the pulled back roots that
induces the specified comparison at every finite level. `KummerTateStatement`
addresses existence and uniqueness of that map over a field where the prime
ℓ is invertible. Passage to the rational Tate line and the constructible
derived category is a further step.
