# Special fibre components and neutral reductions

In the proof of Proposition 4.10.3 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, pp. 72–73, the same fibre component group occurs
in the global boundary and in the local Picard sequence. This module
identifies the two groups used to express that comparison.

Let $k$ be algebraically closed, let $X$ be locally of finite type over
$k$, and let $J\to K$ be a `NeutralInclusion` with $K$ smooth, affine
over $X$ and commutative. Fix a finite support $D$ for the disconnected
fibres and $v$ in this support. Consider
$$
\operatorname{Spec} k \xrightarrow{b} \operatorname{Spec} R
  \xrightarrow{p} X
$$
where the composite has image $v$. This includes the coordinate disc
with $b$ given by taking the constant term.

`specialLabel` sends a rational point of $b^*p^*K$ to the label of its
image in the fibre over $v$. Every label occurs. Indeed, choose a
representative over the residue field of $v$ and pull back along the
factorization of $pb$ through that field. The kernel consists of points
in the identity component. This follows by pulling the neutral inclusion
back twice, tracking its image in each pullback, and using `label_iff`.

`reductionLabel` is the resulting group isomorphism from the quotient of
rational points by the rational identity component to `D.C v`.
`reductionLabel_apply` identifies the image of `reductionComponent`
on any section of $p^*K$ with the label of its value at $b$.

Assume also that $X$ is irreducible and Noetherian and that only the
point specified by $b$ maps into the support under $p$. For an overlap
with a piece avoiding $v$, `exists_reduction_modification` applies
`exists_boundary_modification` to the section. It gives a unique lifted
transition together with existence of a modified $J$-torsor representing
the global boundary of the local reduction. Uniqueness here concerns
the transition. The result does not require a gluing theorem for arbitrary
torsors on the overlap.
