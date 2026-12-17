# The inducing differential on central compact directions

For the grading point $Z$ of a character and a parabolic with the associated root geometry, write $j$ for the inclusion of the complex Levi algebra. The linear functional `leviScalar` is
$$
Y\longmapsto B(Z,jY)-\tfrac12\operatorname{tr}(\operatorname{ad}(jY)|_{\mathfrak u}),
$$
where $B$ is the complexified trace form and $\mathfrak u$ is the ambient nilradical. It vanishes on the derived algebra. Indeed $Z$ centralizes the Levi, so invariance of the trace form and the vanishing of the trace of a commutator give the result on brackets. On the compact Cartan this functional agrees with the inducing differential. The two terms are identified using `trace_compactDual`, the imaginary value of the weight on real compact directions, and `HasRootGeometry.trace_levi`.

For a central real compact direction $X$ of the Levi, its ambient image lies in the compact Cartan since it commutes with the Cartan and the Cartan is self-normalizing. The associated one-parameter subgroup therefore comes from the zero Levi by the compact subgroup equality of `HasThetaStableData`. A fine label supplies a nonzero vector transforming by the inducing character. Differentiating its matrix coefficients gives an eigenvector with eigenvalue `leviScalar` at $1\otimes X$.

The Levi has inner type by `levi_isInnerType` and connectedness of the ambient real points. Thus all its compact elements fix $X$. Compatibility of the group and Lie algebra actions makes the eigenspace invariant, and irreducibility gives the scalar formula on the entire compact type. `central_imaginary` extends it to $i\otimes X$ by linearity.
