# Local tests for an elementary Nisnevich square

`Excision.Square i j` collects the geometric assumptions in
`FppfTorsor.EtaleExcisionStatement`. The maps $i:K\to U$ and $j:K\to D$ exhibit the
pullback over $S$, where $U\to S$ is open, $D\to S$ is étale, and the base change
of $D$ to the reduced closed complement $Z$ of $U$ is an isomorphism.

The gluing of torsor points uses two covering sieves on the big fppf site over $S$.
`coverOfPoints` proves membership in the topology from flat locally finitely
presented arrows through all points. `pieces_mem` applies this to the sieve of
tests admitting a map to $U$ or $D$, since the images of the two schemes cover
$S$. Any two maps to $U$ over $S$ coincide by monicity (`uniq`).

For maps $a,b:T\to D$ over $S$, `split_mem` gives a cover on which the test maps
to $U$ or the restrictions of $a$ and $b$ agree. The second part comes from the
pullback of the open diagonal of $D\to S$ along $(a,b)$. It contains every point
lying over $Z$. Indeed, after base change to $Z$ both maps agree because
$D\times_S Z\to Z$ is an isomorphism, so that base change factors through the
diagonal. This checks the covering assertion on points even for nonreduced tests.

`hom_ext` and `glue` use subcanonicity to compare and construct morphisms over a
covering sieve. In `gluePair`, two natural families of maps to a fixed scheme
agree whenever lifts to both pieces are given. To compare values at two lifts
to $D$, use `split_mem`. Over $U$ both values equal the value from the open
piece, and on the diagonal their arguments coincide. Thus each arrow in the
first covering sieve has a unique common value, and these values glue uniquely.
