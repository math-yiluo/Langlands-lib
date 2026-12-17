# Geometric models for Picard products

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Hypothesis 8.1.9 and Corollary 8.1.14 motivate the passage from a local action to a scheme action over a finite field. This module treats the trivial character and scheme presentations with represented lattice quotients as in `Counting.LatticeComparison`.

For an action of a commutative group $P$ on $M$ with automorphisms $\sigma$ and $\tau$ of the group and the set respectively, a `LatticeModel` over $k$ consists of the following data.

* A commutative group scheme $G$ acts on a scheme $X$, both locally of finite type over $k$. The geometric component group is finitely generated, geometric stabilizers are quasi-compact, and there are represented finite type lattice quotients with separated space quotient.
* Equivalences from $P$ to the geometric point group of $G$ and from $M$ to the geometric points of $X$ respect the action and identify both automorphisms with geometric Frobenius.

`projection` pulls the geometric component projection back to $P$. Both identifications respect every power of Frobenius by induction. For any component map $q$ with the same kernel as `projection`, `fixedEquiv` therefore identifies the two fixed kernels, and `degreeNeutral` gives finiteness in each positive degree for the pulled back projection. The equivalence `twistsEquiv` of twisted groupoids is an application of `freeQuotient` with trivial kernel.

`mass_eq_geometricMass` transfers a `PicardPowers` product with this kernel to `degreeMass` for the trivial character. The groupoid cardinalities agree by pullback of the constant weight, so the equivalence preserves automorphism denominators. To apply `latticeComparison`, choose a prime larger than the characteristic and identify the algebraic closure of the corresponding $\ell$-adic field with $\mathbb C$ as fields. Comparing a model with itself gives finiteness of all positive degree twists. This supplies the other finiteness condition in `powers`.

For two such models over the same finite field, `mass_eq_of_tail` transfers equality of the products for all sufficiently large degrees to the schemes, applies `latticeComparison` for the two trivial characters, and transfers equality back in each positive degree. The theorem assumes the models and the kernel identifications. It does not construct a scheme presentation of an affine Springer fibre.
