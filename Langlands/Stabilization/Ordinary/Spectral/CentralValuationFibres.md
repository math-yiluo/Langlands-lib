# Compact central fibres in ordinary valuation and logarithmic coordinates

Arthur, *A stable trace formula III*, §5, proof of Lemma 5.1, pp. 63–65 and 69–70, considers central translates at a fixed local height modulo central periods. The following result gives the compact kernel needed by `CentralOrbitSlice` before passing to those periods. In the height calculation for Lemma 4.3(a), §4, pp. 54–57, it also supplies the compactness hypothesis in `ordinarySourceLeviProjection` for a closed central subgroup of the ordinary source.

## Restriction of a height

`subgroupHeight` restricts a height chart $D$ to a subgroup $C$, retaining its origin. `compact_subgroupHeight_kernel` passes compactness of $C\cap\ker D_{\rm lin}$ in the ambient group to compactness of the kernel in the subgroup topology. `compact_height_fibre` uses a point $z$ in the fibre over $b$ to write it as $z(C\cap\ker D_{\rm lin})$. Left multiplication is continuous. An empty fibre is compact as well.

## Rational points

Let $M$ be a connected reductive group over a nonarchimedean local field and $C$ a closed subgroup of $M(F)$ contained in its centre. `ordinaryChart_kernel` identifies the kernel of the ordinary valuation chart with the common norm kernel of the rational characters of $M$. Indeed, `valuationCoordinates` is injective and `rationalValuationImageProjection_ker` identifies the kernel before the change of basis. By `Langlands.Plancherel.isCompact_rationalCommonNormKernel_inf_center` the intersection with the full centre is compact. The intersection with $C$ is a closed subset of it, since $C$ is closed and the kernel of the height is an open subgroup, hence closed.

`compact_central_valuation_fibre` and `compact_central_valuation_kernel` now apply the two restriction arguments. For any second locally constant height on $C$ with torsion-free additive target, `central_twist_vanishes` applies `zero_on_compact_height_kernel` to show that its linear part vanishes on this kernel. This verifies the triviality of the unramified twist there. It does not assert the spectral transformation law of `CentralOrbitSlice`.

For a `SourceSpace` with identity twist, `compact_ordinary_source_fibre` transports the result back along `ordinaryLogEquiv` using `ordinaryLogEquiv_linear`. This gives compactness for each individual logarithmic height on the original closed central subgroup. The union over a whole coset of heights need not be compact.
