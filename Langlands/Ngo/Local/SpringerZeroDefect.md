# Regularity of zero-dimensional affine Springer fibres

`Langlands.Ngo.Local.SpringerZeroDefectStatement` formalizes Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Corollary 3.7.2, p. 47, for
the split group on the geometric disc. It includes a criterion using
the local invariant of Proposition 3.7.5 and the regular orbit
description of §3.3.

Let $G$ be split pinned in good characteristic over $k$ with adjoint
action, characteristic map and Kostant section. Let $K/k$ be
algebraically closed and take a generically regular semisimple parameter
over $K[[t]]$. The cameral algebra is finite over the disc ring. The
affine Springer functor admits a presentation by projective stages of
finite type. For every ind-scheme presentation $M$ one has
$$
\dim M=0\quad\Longleftrightarrow\quad\delta=0,
$$
where $\delta$ is the dimension of the local Lie defect.

If $\dim M=0$, the regular open is the entire affine Springer functor
on all affine tests, including nonreduced ones. Its complement has
dimension $\bot$ in the convention of `complementDimension`. For each
Springer comparison the local Picard functor is then isomorphic to the
whole fibre, with multiplication corresponding to the Picard action.

The zero-dimensional conclusion uses only the zero case of the
comparison with the regular dimension. The statement leaves the
dimension of the nonregular locus in positive-dimensional fibres open.
