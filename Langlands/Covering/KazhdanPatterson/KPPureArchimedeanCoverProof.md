# Geometry of the infinite subgroup

`kpPureArchimedeanCover` proves the [finite covering and measure statement](KPPureArchimedeanCoverStatement.md).
Write \(p\) for the full adelic projection, \(j\) for the inclusion of
the infinite matrices with trivial finite part, and \(q\) for the
restricted projection of the purely archimedean subgroup \(E\).

## Restriction of the covering

The product decomposition of the adelic matrix group gives
\(j(q(x))=p(x)\) for \(x\in E\). Conversely, a lift through \(p\) of
\(j(y)\) belongs to \(E\) and has image \(y\) under \(q\). In particular
\(q\) is onto and for every open set \(U\) of the adelic cover one has
\[
 q(U\cap E)=j^{-1}(p(U)).
\]
This proves openness of \(q\). The restriction is continuous, and each
neighborhood on which \(p\) is injective gives a neighborhood in \(E\)
on which \(q\) is injective. The resulting open embeddings show that the
restriction is a local homeomorphism. The kernel consists of coefficients
in the original extension, giving finiteness and centrality.

## Components and measure

The finite central cover is Hausdorff, locally compact and second
countable by `FiniteCoverExponential` and `FiniteCoverTopology`. Apply
`finite_connectedComponents_cover` to `infiniteAdelicGLRealReductive`
with a minimal parabolic pair from `exists_minimalParabolicPair`. This
step uses the lifted Lie group charts and Iwasawa decomposition in
`CoverLieGroup`.

Since \(q\) is proper and onto, the image measure of Haar measure under
\(q\) is Haar measure. Mapping the right translation formula through \(q\)
and evaluating on a compact set of nonempty interior identifies the two
modular characters. The base has trivial modular character by transporting
`infiniteHaar_isMulRightInvariant` for the connected reductive general
linear group scheme along its infinite matrix realization. It follows
that any Haar measure on \(E\) is right invariant and hence inversion
invariant.
