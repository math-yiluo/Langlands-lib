# Cuspidality from factor radicals

The comparison `product_rank_drop` in `LocalAubertProduct` uses
cuspidality of an inducing representation on the smaller standard Levi
in the sign argument of AGIKMS §5.4. This module reduces that condition
to subgroup inclusions and vanishing of Jacquet modules on the factors.

Let a group act on an external tensor through a homomorphism to
`G × H`. Suppose the image of a subgroup `U` contains a subgroup
`S × {1}` and the first representation has zero `S`-coinvariants.
For each fixed vector of the second representation, the quotient map
to `U`-coinvariants on pure tensors is then an `S`-invariant linear map
in the first variable. It factors through the zero space by the
universal property of coinvariants. The same argument works with the
two variables interchanged. `product_coinvariants` concludes by tensor
induction and surjectivity of the quotient map.

In the product coordinates `F.factors` of the supporting Levi,
`F.CoversAt S T W` requires that the image of `W` contain one of the
specified subgroups of either factor acting on that factor alone.
`F.Covers S T` asks for this at every proper standard parabolic's
unipotent radical inside the Levi. `covers_of_maximal` reduces the
checks to omissions of single simple roots. Indeed any proper subset
misses some root, and the unipotent radical is antitone in that subset.
This also handles an empty set of simple roots.

`cuspidal_iff_radicals` reads vanishing of the normalized Jacquet
modules on their underlying spaces of coinvariants. Thus `F.cuspidal`
applies the tensor argument to every proper radical. Finally
`cuspidal_right` specializes the right subgroups to the proper
standard radicals at the residual support index. It supplies the
cuspidality input to `product_rank_drop` given the maximal radical
inclusions and zero coinvariants on the specified left subgroups.
The inclusions themselves depend on the geometric product coordinates.
