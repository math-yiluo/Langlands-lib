# One descent for all signed Weyl elements

`orderedTemperedMatching` proves
[`OrderedTemperedMatchingStatement`](OrderedTemperedMatchingStatement.md).
Fix the ordered parabolic `C` of a presentation `q` at the tempered key
$x$, and write $y$ for its residual key. The proof uses the same field,
packet table and choice of reflections throughout.

## The residual key and its components

By `Presents`, temperedness at $x$ means that every block has Arthur
dimension one. The multiset identity `q.blocks` places each residual
block among those blocks, so the converse implication of `Presents` at
$y$ gives temperedness there. Since `q` has at least one GL block,
`(q.proper hq).smaller` gives the strict decrease needed to apply the
lower-rank hypothesis at $y$. This yields ECR2 and, when `OrderedSwap.Outer`
holds, multiplicity freeness and the label fiber conditions.

`OrderedTempered.central` evaluates the dual block character identity at
the identity. The lift acts trivially on this element, so the two traces
are the dimensions of a block and its conjugate dual. Their equality lets
`PacketTable.central_det_degree` identify the determinant of the central
representative with the standard degree modulo two. The even orthogonal
index has even degree. The argument applies both to $x$ and to $y$.

Away from split $O(0)$, `OrderedTempered.component` proves that the ordered
shift represents the required component. For the even orthogonal group,
`C.F.countRes` gives second countability, hence regularity of the residual
Haar measure. The character of the chosen index-two reflection is $1$ on
the identity subgroup and $-1$ off it. Applying
[`residualAction`](ResidualActionProof.md) with this character, the central
determinant calculation and the packet hypotheses gives independence,
component tests and the determinant action on occurrences. The reflection
lies outside the identity subgroup and squares to one. It represents the
shift off the determinant kernel, while the identity represents the shift
on the kernel. For the other group kinds the shift is always the identity.
In particular the representative at $s=0$ is the identity since zero lies
in the kernel. At split $O(0)$ the condition `OrderedSwap.Outer` fails,
so every shift is the identity and no `ResidualComponent` is required.

## From ordered transfer to matching

For each residual representative $s$, apply
[`orderedResidual`](../CoTempered/OrderedResidualProof.md) to the image
and lifting hypotheses, the geometry of `C.Y s` and ECR2 at $s$. Its first
conclusion is `Generic.ProductECR`. Its second describes how the residual
source distributions depend on the prescribed component and supplies
transfer to sums of tensor tests on the very orbits of `C.Y s`.

`GeneralLinear.exists_twists` chooses one descent $U$ from the GL sources
of `C`, using a single operator for each occurring label even when it
repeats. The equality `U.θ = C.θ` transports the signed lift formulas and
the involutivity on each occurring block to $U$.

Now fix a signed Weyl element $w$ and a representative $s$. The second
conclusion of `orderedResidual` gives a `LeviCycles.Residual` on the orbit
index used by `C.orbit U hU w s`. Combining it with the cycle data, the
source and target formulas and the paired trace normalization from that
orbital datum gives a `LeviCycles.Formula` at the prescribed shift.
[`LeviCycles.Formula.matched`](../CoTempered/LeviCyclesProof.md) uses the
signed lifts and involutivity to obtain a GL transfer with nonzero stable
value. It combines the GL and residual transfers and matches the
complementary orthogonal component with zero. Thus `LeviProduct.Matching`
is inhabited for every pair $(w,s)$, including at split $O(0)$. The
matching witnesses may depend on the pair. The descent $U$ is common to
all of them.
