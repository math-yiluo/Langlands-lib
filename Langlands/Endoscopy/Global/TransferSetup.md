# Realized transfer data and local image loci

For the ordinary transfer of Arthur, *A stable trace formula I*, §4,
pp. 57–62, `TransferSetup` takes a [realization](Setting.md) of the
endoscopic datum and an automorphic central character \(\zeta\). It
specifies the [auxiliary data](Auxiliary.md), the inverse image of the
central subgroup, its target character and the compact levels on both
sides.

The source [tests](PlaceTests.md) use the original local components. Their
space depends only on the original group, the central data and the levels.
The target uses the designated component of the auxiliary group at each place.
`target_character` pulls the defining adelic character identity back along
the single-place map. Thus `target_eval` gives
\[
  f'_v(zx)=\widetilde\eta_v(z)^{-1}\zeta(\operatorname{pr}(z_v))^{-1}f'_v(x),
\]
where \(\widetilde\eta\) denotes the specified extension of the kernel
character and \(z_v\) the corresponding adelic element. `GoodOutside`
requires relevance, admissibility of the exceptional set, unramifiedness
of the datum and auxiliary data away from it, and agreement with the
integral subgroups there. In particular `auxiliary` requires the specified
auxiliary integral subgroup at every good finite place to be the integral
points of a reductive integral model. `GoodOutside.targetHyperspecial`
transports this witness to the target test level using `targetIntegral`.
These conditions persist on enlargement.

`locus` uses the [local image relation](Image.md) after projection to
\(G'\). Each target index already represents a strongly regular point
upstairs. To select the strongly \(G\)-regular rows, require that its
projection lie in an admissible torus with strongly regular image in the
quasi-split inner form. The additional condition of stable matching with
a point of an actual source component belongs to the image relation.
`regular_of_image` verifies the implication. In particular the row set
retains rows for which the rational image set is empty.

`matrix` uses these loci in [PlaceMatching](PlaceMatching.md), taking
orbital measures, normalized local factors and rational transversals as
inputs. The geometric setup alone does not prescribe the scalar
normalization of the transfer factors.
