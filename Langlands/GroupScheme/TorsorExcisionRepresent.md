# Representability of the compatible families

Let $G$ be an open subgroup of an affine group scheme $H$ over $S$. For each
patch $B=(P,Q,e)$ on an elementary Nisnevich square, `Excision.represent`
constructs a scheme representing `families B`. This is the application of
`PresheafTorsor.OpenModel.globalModel` to the sheaf and action from
`TorsorExcisionFamily`.

A single fppf cover with a section is needed for the open-image construction.
Use the disjoint union of the total spaces of $P$ and $Q$. Each composite to
$S$ is flat and locally of finite presentation. These properties pass to the
coproduct by locality on the source. Surjectivity follows from the two torsor
projections and the covering of $S$ by $U$ and $D$.

The identity points on the two total spaces give sections by `fromP` and
`fromQ`. For `sigma_section`, the component inclusions form an fppf covering
family. Two maps into a single component with equal composites coincide by
monicity. A test mapping compatibly to two different components is empty, and
`emptyTest` gives uniqueness of sections there using the empty covering sieve.
Thus the two sections glue by the sheaf condition. The representation theorem
applied to this section imposes no finiteness assumption on the open subgroup.
