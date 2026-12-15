# A compact open level adapted to a local test

`kpTraceAdaptedUnit j χ b f` says that $f$ is a level unit for a compact
open subgroup $L$ fixing $b$ under left translation. This local construction
supplies one input to the convolution criterion of `KPTraceLevelConvolution`.
The character $χ$ is the actual transformation character of the test, so for
an anti-genuine test one takes the inverse of the coefficient character.

For an injection $j$ from a finite coefficient group into a locally compact,
Hausdorff, totally disconnected group, `exists_kpTraceAdaptedUnit` works for
every locally constant compactly supported $b$. Apply the right level lemma
of `KPTraceSmoothTensor` to the function composed with inversion. Van Dantzig's
theorem supplies a compact open subgroup in the resulting neighbourhood that
also avoids all nonidentity elements in the image of $j$. Thus the translates
$j(a)L$ are disjoint. Define $f$ on each such translate by $χ(a)$ and set it
to zero elsewhere. Its support lies in a finite union of compact sets, and
right invariance under $L$ gives local constancy.

`kpTraceAdaptedUnit.properties` applies `kpTraceLevelUnit.convolution` when
$b$ transforms by $χ$ to obtain $f*b=c b$ with $c$ nonzero for any chosen
Haar measure. The lemma `kpTraceLevelUnit.left` also shows that a level unit
is itself left invariant by its level when the coefficient image is central.
This allows reuse of the original unit at unramified places.
