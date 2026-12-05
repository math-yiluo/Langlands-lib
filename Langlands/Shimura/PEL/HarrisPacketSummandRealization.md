# Hilbert closures of stable Harris compact-finite subspaces

Let \(P\) be a Hilbert realization for the Harris real similitude group, with
central character and a unitary action on the norm-one subgroup. The submodule
`harrisSummandClosure P S` is the closure in the Hilbert space of the image of
\(S \subset P_{K_\infty}\) under the inclusion of compact-finite vectors.
This construction uses the given Hilbert topology and the actual
\(K_\infty\)-finite subspace of \(P\).

The theorem `harrisSummandClosure_projection` assumes that \(S\) is stable
under \(K_\infty\) and under the complex Lie algebra. It shows that the
compact-finite vectors of the closure are exactly the image of \(S\), and
that the orthogonal projection onto the closure commutes with the action
of each element of multiplier one. In particular, both the closure and
its orthogonal complement are invariant under the multiplier-one group.
The multiplier-one part of the construction provides a restriction step
for applying the discrete-series cohomology calculation of Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition, Chapter II, §§5.3–5.7, to the Harris
similitude setting of Kottwitz (1992), p. 659.

The Lean proof uses `isFiniteVector_harrisCompactFactor_iff` to work with
the compact group \(K_0=K_\infty\cap\ker\nu\), where \(\nu\) is the
multiplier. Admissibility for \(K_0\) and
`mem_compactSubrepresentation_of_mem_closure` recover the finite
subspace inside the closure. The projection commutes with \(K_0\) by
unitarity, so it preserves compact finiteness. For a real Lie algebra
element in the kernel of the infinitesimal multiplier, differentiating
unitarity gives skewness on the compact-finite vectors. Stability of \(S\)
and this skewness give commutation of the projection with the
infinitesimal action there. The proof uses
`commute_oneParameter_of_compactFinite` to pass to the corresponding
one-parameter group. The real adjoint action supplies the continuous
family of derivatives of translated vectors used in that lemma.
Finally, `multiplier_eq_one_mem_of_exp` gives commutation with the
whole multiplier-one group.
