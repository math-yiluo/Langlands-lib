# Simplicity of a perverse sheaf with irreducible lisse cohomology

The comparison of arithmetic semisimplifications in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6 motivates relating simple objects of the middle heart to irreducible representations on the smooth locus. The result here concerns the passage from an irreducible local system to a simple object. The representation-theoretic identification is separate.

Let $X$ be smooth affine and irreducible of relative dimension $d$ over a finite field $k$, with $\ell$ invertible. Suppose $K$ in the middle heart has lisse ordinary cohomology. If its [adic local system in degree $-d$](PerverseLisse.md) is irreducible, `simple_of_irreducible` proves that $K$ is simple.

## The lowest ordinary degree

On a Noetherian space of dimension at most $d$ with the middle truncation at zero, `mono_ordinary` shows that $H^{-d}$ takes monomorphisms of perverse sheaves to monomorphisms. Complete a monomorphism to a short exact sequence using its cokernel and use the [distinguished triangle in the heart description](../../Geometry/Perverse/GenericRankProof.md). The preceding term of the ordinary long exact sequence is $H^{-d-1}$ of the cokernel, zero by the ordinary lower bound.

On an irreducible scheme of dimension $d$ over a field, `ordinary_vanish_of_lisse` shows that a perverse sheaf with lisse cohomology has ordinary cohomology only in degree $-d$. It combines the lower bound with the [upper bound for lisse cohomology](../../Geometry/Perverse/LisseSupportBoundProof.md). For a scheme morphism $j$, `adicOrdinaryPullIso` identifies the adic pullback of any ordinary cohomology sheaf with the adic sheaf of the corresponding cohomology after derived pullback. It uses the comparison of pullbacks under the adic to condensed equivalence and `pullOrdinaryIso`.

## A dense open for the subobject

The nonvanishing of the irreducible local system implies $K\ne 0$. Given a nonzero monomorphism $A\to K$, [generic lissity](../../Geometry/Perverse/GenericLissityProof.md) gives a nonempty irreducible affine open $j:U\hookrightarrow X$ where the ordinary cohomology of $A$ is lisse. Open restriction preserves monomorphisms in the middle heart. Regularity of $X$ and density of $U$ allow the use of `IsIrreducibleAdicLocalSystem.adicUpperStar` in `WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyPullback`. Thus the monomorphism of local systems in degree $-d$ has zero source or is invertible. All other degrees vanish on both sides, so ordinary cohomology detects the same alternative for the restricted perverse morphism.

By [the lisse boundary theorem](../../Geometry/Perverse/LisseBoundaryProof.md), $K$ has no subobjects or quotients supported on the complement of $U$. The zero source alternative would force the original map to vanish. In the invertible case `NoBoundary.epi_of_map` shows that the original monomorphism is also epic, hence invertible.
