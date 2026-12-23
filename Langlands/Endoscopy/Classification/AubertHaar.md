# One Haar normalization for the two GL charts

Let `Y` be a packet `GLComparison`. A `Y.SchemeModel α` identifies the
rational points of a connected reductive group with the matrix group of
the GL complex by a continuous multiplicative equivalence. It carries the
rational action of the involution to the matrix twist. The constructors
`splitModel` and `unitaryModel` use `SplitGL.group` and `RestrictedGL.group`
together with their respective matrix homeomorphisms. These constructors
assume agreement of the complex's twist with the corresponding formula.
The unitary constructor uses a finite extension of nonarchimedean local
fields of characteristic zero with its module topology.

Write $t$ and $s$ for the two charts from the rational points to the GL
groups of the new and original keys. For a model `Z`, `Z.dg` is the pushforward
of the new key's Haar measure by $t^{-1}$. It is a Haar measure since $t$
is a continuous group equivalence. The pushforward under $t$ recovers the
given measure by cancellation. The pushforward under $s$ is its transport
along $s\circ t^{-1}$, which is exactly `Y.transport.changeGL` by
cancellation of the shared matrix coordinates. Thus `map_old_iff` says
that the second pushforward is the prescribed Haar measure if and only
if `Y.transport.SameHaar` holds.

`Z.source m` uses this normalization and the orbit measures `m` in the
construction of `InvolutiveGroup.source`. Its character is trivial. In
characteristic zero, `Z.coordinates m h` gives the two comparison charts
assuming `h : Y.transport.SameHaar`. The construction picks a compact set
with nonempty interior in the rational group. Each of its images is
compact and measurable, and the measure of that image is the measure of
the original set by the pushforward computation and injectivity. These
are the two exact volume equalities required by `GLComparison.Coordinates`.
