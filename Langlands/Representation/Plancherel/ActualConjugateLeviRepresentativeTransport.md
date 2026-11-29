# Representative transport in actual compact charts

The transport on a source-normalized product coefficient fiber applies the
inducing isomorphism to vectors and inverse pullback to smooth functionals.
The bilinear contraction is unchanged at each point of the compact integral,
so the actual coefficient map with the prescribed compact Haar probability
commutes with this transport.

If removal of the two parameter twists gives one fixed map on coefficient
values, the transport has constant value in the fixed compact charts. This
follows by evaluating on the product compact subgroup. In particular, removal
of a common twist commutes with transport by a fixed inducing isomorphism.

For a continuously reindexed comparison, composition with two such
transports is locally finite in the fixed charts. The composition and the
second comparison preserve the same coefficients. Dense source coefficient
injectivity and surjectivity of the second comparison give equality on the
dense locus, and weak continuity extends it to every unitary parameter.

`actualComparison_inducing_transport` takes the reindexing to be the
identity. It uses the unitary parameter on the source and its conjugate on
the target to twist the two fixed inducing isomorphisms.

This is an internal consequence of the actual compact coefficient integral
and the evaluation description of the untwist chart in `ProductCompactPicture`
and `ActualConjugateLeviCompactChartFramework`, together with the regularity
and coefficient injectivity used in the conjugate-Levi coherence proof.
