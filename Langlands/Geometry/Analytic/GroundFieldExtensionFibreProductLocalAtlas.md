# Scalar extension of the local fibre-product atlas

Let \(K\to L\) be an isometric embedding of complete non-Archimedean fields
and \(A\to C\leftarrow B\) a pair of compatible strong maps of affinoid atlas
presentations over \(K\). Assume `HasAllLocalDomains` on the atlases of \(A\),
\(B\) and \(C\), so every local affinoid domain is already a chart range.
The homeomorphism compares scalar extension of `FibreProduct.localAtlas`
with the quotient obtained by extending the full original pair chart system.

The local fibre-product atlas chooses a good original chart pair for each nonempty good chart range. Its scalar extension uses the bounded restrictions for arbitrary included ranges. For such a restriction, the projection of an extended source point lies in the original smaller range and the original larger range. Equality of its representatives gives a common subpair through that point. The original range restriction agrees there with the two pair restrictions. The inverse-image formula for bounded scalar extension lifts the extended point to this common subpair and proves the compatibility of the range restriction on the extended quotient.

Consequently the extended local atlas maps to the extended pair quotient chart by chart. Points having the same image have a common subpair that is good by downward closure. Its representative chart supplies the common witness in the extended local atlas. Surjectivity and continuity of the inverse use good subpair neighbourhoods in each original pair spectrum. The inverse images of these neighbourhoods under the spectrum projections give neighbourhoods in the extended pair spectra. On each of them the inverse is continuous by its bounded chart formula. This gives a homeomorphism of the entire spaces.

This applies Berkovich's gluing of affinoid fibre products and scalar extension in *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, printed pp. 29–30 (PDF pp. 26–27). Literature ID `berkovich-1993-etale-cohomology`, SHA-256 `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
