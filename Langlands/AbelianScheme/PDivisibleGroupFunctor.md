# Functoriality of the abelian \(p\)-divisible group

`Langlands.AbelianScheme.pDivisibleGroupFunctor` sends an abelian scheme
over an affine base to its tower of \(p\)-power torsion kernels.
It sends \(f\colon A\to B\) to the maps \(A[p^n]\to B[p^n]\) given by
restricting \(f\) to the kernels. The restricted maps commute with the
inclusions because their composites with \(B[p^n]\hookrightarrow B\)
agree by `GroupScheme.torsionMap_ι` and
`GroupScheme.torsionInclusionOfDvd_ι`. The inclusion naturality yields
naturality for the multiplication transfers by
`PDivisibleGroup.naturalTransformation_transferCompatible`. The identities,
composites and pointwise sums of homomorphisms restrict level by level,
making this an additive functor.

`Langlands.AbelianScheme.rationalPDivisibleGroupFunctor` first sends an
integral homomorphism to its tower map and then includes it in the rational
category of towers. The rational category is \(\mathbb Q\)-linear via
the rational scalars on its \(\mathbb Q_p\)-linear Hom groups.
`Rationalization.lift` therefore extends the composite to abelian schemes
up to isogeny. It agrees with the integral construction on integral
homomorphisms. This is the functor on the actual kernel towers underlying
Waterhouse's use of the \(p\)-divisible group \(A(p)\) and its contravariant
Dieudonné module in *Abelian varieties over finite fields*, §1.2.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
