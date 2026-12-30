# Extending the regular elliptic values to the negative coset

Let $S$ be `regularLocus` on the connected slice, mapped into the coset of determinant $-1$ by `negativeCoset`. `extendRegular` uses `regularTransform` on the image of $S$ and an arbitrary supplied array $V$ elsewhere in the coset. All values of $V$ on the image of $S$ are ignored.

When the distinguished weight is zero, measurability of the pullback of each component of $V$ suffices for measurability of the combined array, by the measurable partition and `measurable_regularTransform`. At the shifted weight of a stable source, with positive rank parameter $m$, `isFactoredOn_extendRegular` proves the factored comparison for the restriction to $S$, for every choice of the auxiliary characters. The proof uses `selectedCoordinates_spec` at each point of $S$ and `factoredComparison_iff_regularTransform`.

## Trace criterion

`existsUnique_extendRegular_iff` concerns a bicontinuous rotation model, Haar measure, a Cartan positive system with preconnected Cartan, independent frame forms, a discrete orthogonal match, stable section, oriented spectrum, orthogonal blocks and row extensions. For a fixed weight and fixed $V$, existence of a unique family of orthogonal lifts realizing the combined densities on all tests and signs is equivalent to the conjunction below.

* On the complement of $S$, the supplied array agrees almost everywhere with its reconstruction by the alternating transform of its recovered coefficients.
* For each oriented class $X$, the intrinsic scalar `regularSlice` at the support signs of $X$ is locally integrable for the restriction of Haar measure to $S$. The recovered coefficient from $V$ is locally integrable for the complementary restriction.
* The sum of the two restricted test integrals satisfies `IsTraceSlice`. Thus one common test normalizes all the proposed traces to one and the ordinary average with this test recovers each proposed trace.

Apply `existsUnique_cosetDensity_iff` to the combined family. On $S$, `recoverTrace_regularTransform` and `regularTransform_eq_alternating` give the coefficients and reconstruction directly, using the support bijection from the discrete match. On the complement use the supplied array. Split local integrability by testing against smooth compactly supported functions and split their integrals by the measurable partition. This argument works for any weight, independently of the stable source used to interpret the regular values geometrically.

The criterion leaves existence of suitable complementary values, local integrability and the ordinary trace identities open. Its uniqueness concerns the lifts for a fixed array.
