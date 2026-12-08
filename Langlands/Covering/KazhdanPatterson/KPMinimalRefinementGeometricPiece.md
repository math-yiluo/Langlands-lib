# The least-modulus geometric Jacquet piece

`HasKPRefinementBlockWeakClass` asserts that the fine factors over a selected
coarse block all have a prescribed weak class.

Consider the Jacquet module of an irreducible genuine induced representation
along a two-block Levi. Suppose a minimal Weyl representative gives a relative
Jacquet module on the source intersection that is an irreducible metaplectic
tensor product. Each fine factor in one selected target block comes from a
source factor of the same weak class. The modulus of this class is the least
modulus in the weak support, and the number of these factors is the number of
entries of least modulus. Assume that the support admits the corresponding
scalar cut, that the product calculus holds, and that positive-rank shapes
admit cochain-one cocycle comparisons.

`exists_genuineTensor_minimalRefinementGeometricPiece` conjugates the source
Jacquet module and decomposes it as a genuine tensor in the target fine Levi.
Conjugation identifies the weak classes of corresponding factors, so the
selected target factors have the prescribed class. Their powered scalar
lifts act with the least modulus. The geometric lemma places the relative
induction of this tensor in the original Jacquet module as a subquotient,
and the least-modulus criterion gives its irreducibility.

The comparison is derived from the geometric lemma for the cover in Kaplan,
Lapid and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Proposition 5.7, p. 1071. The source-to-target selection is a formulation for
computations such as the common-endpoint split in Mínguez and Sécherre,
*Représentations lisses modulo ℓ de GL(m,D)*, §7.3.3, pp. 853–854.
