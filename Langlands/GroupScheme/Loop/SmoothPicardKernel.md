# A smooth local Picard kernel over the coefficient field

Let \(f:J\to H\) be a homomorphism of smooth affine commutative groups
on \(K[[t]]\), invertible on \(K((t))\). In the setting of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§3.8 and 3.11,
the kernel on the framed local Picard groups can be constructed over
the residue field \(K\) itself.

`SmoothPicardKernel` combines a `PicardKernelModel` with a positive loop
quotient on the same group, smoothness, and the dimension formula.
`ofGenericIso` chooses such a model. The construction uses
`Jets.exists_positiveQuotient_rank` over \(K\). It realizes the jet
quotient as a kernel on framed torsors using
`PositiveQuotient.kernelPresentation`, injectivity under coefficient
injections, faithfully flat local loop representatives, and descent of
loop classes over Noetherian coefficient rings.

`smooth_dim_eq_lieRank` compares both sides with their values over an
algebraic closure. The topological Krull dimension is unchanged by
`AffineWeil.dim_baseChange`. The Lie algebra of the pullback is the
scalar extension of the original Lie algebra. Translation over the
algebraic closure gives the dimension there. Thus the Lie rank
calculation of the jet quotient gives its dimension over \(K\).

Given colength \(r\), `sequence` supplies `HasPicardSequence f r`,
using the local lifting and geometric point arguments of `PicardBoundary`.
For a finite separable extension \(K/k\), `residue_dim` gives the
dimension \([K:k]r\) of the Weil restriction. `residue_dim_of_extension`
allows the colength calculation to be made on any coefficient extension
where the homomorphism is identified by a `DiscMapExtension`.
