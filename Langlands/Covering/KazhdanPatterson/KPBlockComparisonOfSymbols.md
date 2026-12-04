# Block comparisons for finite-exponent Kazhdan–Patterson covers

`Langlands.CentralTwoCocycle.productComparisonOfBlockMaps` works on a finite
product of groups. A cochain comparison of the pullbacks of two central
cocycles to each factor gives a homomorphic lift of that factor to the ratio
cover. If the cross-factor commutator ratios of the two cocycles agree, those
lifts commute. Their product is then a section of the ratio extension, and its
coefficient is a comparison cochain on the product.

`kpBlockComparisonOfSymbols` applies this to a block shape `B` of `s`. Its
setting is a field `F`, a commutative coefficient group `A`, and a common
natural number `n` whose image in `F` is nonzero (`hn : (n : F) ≠ 0`) and which
annihilates the coefficients (`hA : ∀ a : A, a ^ n = 1`). In every rank `r` the
hypothesis `hc r` says that the kernel of the Steinberg projection
`typeASteinbergProjection r F` is central, and `ρ r` is a homomorphism from that
kernel to `A`; together they define the Steinberg pushout covers. Further data
are a bimultiplicative symbol `H : Fˣ →* Fˣ →* A` and an integer `c`.

The cover on `GL_s(F)` is the normalized cocycle `steinbergKPCocycle` with
parameter `0`, multiplied by the determinant twist `determinantTwist H c`. The
block Levi cocycle `blockLeviCocycle` is built from the same covers of the
blocks. Under these standing data, the two hypotheses are that `H` is skew,
`H x y * H y x = 1`, and that in every rank `r` every Steinberg torus defect
has coefficient `ρ r (typeASteinbergDefect α x y) = H⁻¹ x y`. Each consecutive
coordinate block then has the comparison `kpCoordinateComparisonOfSymbols`,
which uses the same `n`, `hn`, `hA`, `hc` and `ρ`, because the two coroot
symbols agree. The diagonal formula `steinbergKPCocycle_diagonal` in the ambient
cover gives the same cross-block commutator ratio as the block Levi cocycle
(`blockLeviCocycle_cross_ratio`, `ambientCrossBlockRatio`); this calculation
also uses the exponent `n` and its nonzero image in `F`. The resulting map
preserves the coefficients and covers the block diagonal inclusion
`B.leviEmbedding F`.
