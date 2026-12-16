# The fixed dual center for an exchanged pair of simple coroots

`Langlands.Endoscopy.Nonstandard.DualCenterData.Swap.test` proves
`Swap.TestStatement` for the [exchanged pair](DualCenterCoefficient.md#an-exchanged-pair).
In the order `none`, `some false`, `some true`, the fixed center consists
of the triples $(1,t,t)$ with $t\in\mathbb C^\times$. The Levi condition
sets the first coordinate to one, and the transposition equates the last
two. Conversely, every such triple satisfies both conditions.

The orbit map `Option.isSome` labels the Levi orbit by `false` and the
exchanged pair by `true`. The proof makes `true` the unique element of
`data.leviᶜ` by considering both Boolean values. Hence `Fintype.card_unique`
gives rank one, and `Fintype.prod_unique` evaluates every product over the
omitted orbits at `true`.

For `three` and `six`, the [kernel formula](DualCenterKernelProof.md)
therefore gives orders `three.power true` and `six.power true`, respectively.
The powers on the Levi orbit act on the value one and contribute no factor.

| Multiplier $n$ | Map on $t$ | Kernel order | Normalized order |
| --- | --- | --- | --- |
| $3$ | $t\mapsto t^2$ | $2$ | $2/3$ |
| $6$ | $t\mapsto t^4$ | $4$ | $4/6=2/3$ |

In Lean, the first clause of the [coefficient formula](DualCenterCoefficientProof.md)
for `three` reduces the normalized order to `data.b true`, which is $2/3$.
Its second clause applied to `six` gives equality of the two coefficients.
Symmetry puts `six.coefficient` on the left as in the statement.
