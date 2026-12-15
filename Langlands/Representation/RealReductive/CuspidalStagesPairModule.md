# Harish-Chandra modules of the outer inductions

`hilbertPairModule` uses the smooth compact-finite vectors of a Hilbert
representation with their natural compact and infinitesimal actions. The
identity equivalence exhibits this module as a Harish-Chandra model in the
sense of `RealReductiveGroup.IsHarishChandraModel`.

`isPairModuleDirectSum_of_orthogonal` restricts each of a finite family of
isometric group intertwiners to these spaces. The restricted maps intertwine
the compact group by restriction of the original identities. They intertwine
the Lie algebra by `harishChandraSpaceMap_lie`. Orthogonality and spanning
give `orthogonalSumHarishChandraEquiv`, whose forward map is exactly the sum
of the restrictions. Its inverse uses the adjoints of the embeddings. Hence
the sum map is bijective, as required by `IsPairModuleDirectSum`.

For cuspidal induction in stages, `CuspidalInductionSummands.isPairModuleDirectSum`
applies this result to the embeddings from `exists_induced_embeddings`.
This gives the algebraic direct sum involved in the comparison of the
principal series and the outer inductions in Vogan, *Representations of
Real Reductive Lie Groups* (1981), Theorems 6.6.14–6.6.15, printed
pp. 418–421. The argument is internal to the Hilbert models and makes no
identification with a cohomologically induced module.
