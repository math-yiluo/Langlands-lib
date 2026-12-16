# Ind-projectivity of the affine Grassmannian of a reductive group

`Langlands.Ngo.ReductiveGrassmannianIndProjectiveStatement` is a proposition
at universe `u`. This file states it and does not prove it.

It quantifies over a finite field $k$, a field $K$ with a structure of
finite-dimensional $k$-algebra, and a group scheme $G$ over
$\operatorname{Spec} K[[t]]$ that is reductive in the sense of
`Langlands.GroupScheme.IsReductive` (smooth and affine with connected
reductive geometric fibres). It asserts that the functor

$$A \longmapsto \texttt{grassmannian}\ G\ (K \otimes_k A)$$

on commutative $k$-algebras, the composite of
`Langlands.CommAlgCat.extendScalars` with
`Langlands.GroupScheme.Loop.grassmannian G`, has a presentation $P$
(`Langlands.IndSchemePresentation`) with projective stages
(`P.Projective`). Thus there are projective $k$-schemes $X_0, X_1, \dots$
with closed immersions $X_n \to X_{n+1}$ whose $A$-points inject into the
isomorphism classes of $G$-torsors on $\operatorname{Spec}(K \otimes_k A)[[t]]$
with a section over $\operatorname{Spec}(K \otimes_k A)((t))$, naturally and
compatibly in $A$, and together exhaust them. The tests $A$ are arbitrary
commutative $k$-algebras, not only Noetherian ones.

## Correspondence with the source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39. Notation of p. 39: $k$ is finite, $\mathcal O_v$ is
complete of equal characteristic with residue field $k_v$ a finite
extension of $k$, a uniformizer $\epsilon_v$ is chosen, and $G$ is a
quasi-split form over $X_v = \operatorname{Spec}\mathcal O_v$ of a split
reductive group. Here $K$ plays the role of $k_v$ and $\mathcal O_v =
K[[t]]$ with $t = \epsilon_v$; since $k_v$ is finite, $\mathcal O_v$
contains a unique coefficient field and this identification holds as
$k$-algebras. For an affine $k$-scheme $\operatorname{Spec} A$, Ngô sets
$X_v \hat\times S = \operatorname{Spec}(\mathcal O_v \hat\otimes_k A) =
\operatorname{Spec}(K \otimes_k A)[[t]]$ (see
`Langlands.CommAlgCat.extendScalars`), and the affine Grassmannian sends it
to the isomorphism classes of $G$-torsors on $X_v \hat\times S$ with a
trivialization on the complement of $\{v\} \times S$, that is on
$\operatorname{Spec}(K \otimes_k A)((t))$. A trivialization of a torsor is
the same as a section, which is how `grassmannian` frames its torsors. Ngô
then asserts, citing [33, Prop. 2], that this functor is represented by an
inductive system of projective $k$-schemes indexed by the integers, with
closed immersions as transitions. The proposition here is that assertion,
expressed with `Langlands.IndSchemePresentation` and `P.Projective`.

Differences in scope, all making the statement apply more widely:

- the printed definition tests with Noetherian affine $k$-schemes, while the
  proposition requires the presentation on every affine test;
- the group is only assumed reductive, not a quasi-split form of a split
  group.

The characteristic hypothesis $p > 2h$ of Ngô's local setting plays no role in
§3.1 and is not assumed.
