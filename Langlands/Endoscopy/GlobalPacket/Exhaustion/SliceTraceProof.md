# Proof of continuity of the infinite-place table

`sliceTrace` uses a bounded continuous dual function for each finite local test $v$. Continuity and compact support hold on local slices by projection of compact support from the adelic group, since the central subgroup is trivial, and pass to their span. Use

$$z(x)=\frac{\overline{v(x)}}{\int v(y)\overline{v(y)}\,d\mu(y)}.$$

If $v$ is nonzero, continuity and positivity of Haar on open sets give a strictly positive integral of $|v|^2$. Thus the pairing of $v$ with $z$ is one. This identity is only used for $p\in S_j$ when a separated presentation of a generator is given. Vanishing of such a finite test would force the entire generator image to vanish by the product formula and positivity of the Haar scalar, contradicting `SliceFamily.separated`.

For each table index take the product of the infinite coefficients and the finite dual functions at the displayed places, composed with the adelic projections. This is continuous and bounded by the product of the supremum norms. Pairing against it is linear and bounded for the parameter seminorm, since the latter is exactly the Haar $L^1$ norm of the test. The coordinate maps assemble into a continuous linear map to the product.

For a generator, split adelic Haar into the measures on the displayed set and the complementary measure. The threshold is contained in the displayed set. The scalar relating the measures is absorbed by the normalized product presentation. The complementary unit has measure one. Product integration therefore gives the product of the displayed pairings. The finite ones all equal one, leaving precisely the required product at infinity. The map itself was defined directly on the adelic test, independently of its presentation.
