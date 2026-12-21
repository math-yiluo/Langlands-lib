# Compact types and simultaneous transfer

`Langlands.Endoscopy.Archimedean.CompactTransfer.CompactTransferReductionStatement` isolates the argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5, printed pp. 461–464. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. See also IV.1.1, p. 424, for the real setting and IV.3.3, pp. 460–461, for the character identity used to compute the rows.

## Tests

`Tests` retains a topological `TwistedSpace` of points, a maximal compact subgroup $K$, and a specified complex subspace of continuous functions. `KType` uses continuous irreducible representations of $K$ on $\mathbb C^n$ with arbitrary $n$. Choosing multiple isomorphic models does not change the isotypic sum. `Tests.left` and `Tests.right` act on all functions by

$$
 (\lambda_k f)(\gamma)=f(k^{-1}\gamma),\qquad
 (\rho_k f)(\gamma)=f(\gamma k).
$$

`Tests.HasTypes` tests membership in both sums of isotypic subspaces for the same set of allowed types. `CompactSplitting.isotypicPart` is the sum of the images of all intertwiners from the specified type. Each nonzero image is simple. A vector in such a sum lies in a finite sum of those simple subrepresentations, so its cyclic subrepresentation decomposes into allowed types. Conversely a decomposition of its cyclic subrepresentation gives membership by the inclusions of the summands.

The index $I$ of `Source` enumerates the components of a real K-space in IV.3.5. The source tests form their finite product. The compact types in `Types` form a disjoint union, tagging each type by the component to which its compact group belongs. `KFinite` takes the union over finite sets of those types. These two uses of K are independent. For one group take a singleton $I$.

Each datum $d\in D$ has its own `Target`, with `Stable` the quotient of its tests by `ker`. `Image` demands the existence of a representative of the stable class with the stated type bound. It places no restriction on other representatives. The application uses smooth compactly supported tests on the source and the auxiliary central-character tests on $\widetilde G'_1(\mathbb R)$ on the target, with compact support modulo $C_1(\mathbb R)$, the prescribed $\lambda_1$ convention and the kernel of stable orbital integrals. Haar measures are fixed as in IV.3.4–5.

## Hypotheses of the reduction

* The two indexing sets $I,D$ are finite. The maps $T_d$ go from source tests to the respective stable quotients.
* `Spectrum` records scalar coordinates of a linear transform, indexed in the application by a Levi, a basis element and a complex parameter. Its `label` is the spectral type of the basis element, independent of the parameter. `Supported` denotes vanishing outside a finite set of labels. `AllowsCuts` requires that every coordinate truncation by a finite set of labels is realized by a source test.
* `TypeComparison` on the source expresses IV.3.4 (1)–(2). A finite set of compact types gives a uniform finite set of spectral types. Conversely, on each finite set of spectral types, all transforms in the image can be realized with a uniform finite set of compact types. Equality here is equality of transforms, allowing a change of representative. Each stable transform is injective and satisfies the analogous comparison with `Image`.
* `Rows` gives the finite expansion from p. 463 at each scalar coordinate $y$. Its coefficient function is finitely supported, and for each nonzero coefficient the source label equals $q_d(\operatorname{label}(y))$. Here `orbit` is the finite-fibre map $q_d$ from auxiliary spectral types to source spectral types. An irrelevant Levi has the zero row. The expansion and the compatibility with infinitesimal characters are inputs to this reduction.

## Conclusions

`Control` includes the assertion for an individual compact-finite test and both uniform assertions. A fixed finite set of source types gives, for each datum, a finite set of target types independent of the test. Conversely, fix finite sets of target types for all data. There is a single finite set of source types such that whenever the transfers of $f_0$ have representatives with the given types, one test with the bounded source types has exactly the same transfers as $f_0$ for **every** datum. This restriction to the simultaneous image is essential. Taking a singleton $D$ yields the one-datum version.

The reduction applies beyond reductive groups. The intended triplets have real points, twisting of finite order on the center, unitary $\omega$ and a minimal Levi in good position with $K$ on each component. These features enter the construction of the transforms, the compact and spectral comparisons, and the rows. The statement here assumes the specified comparisons and coordinate identities. It does not construct the transforms or prove those representation-theoretic inputs.
