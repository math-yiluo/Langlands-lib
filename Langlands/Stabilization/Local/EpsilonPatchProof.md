# Clopen corrections in the compact orbital quotient

`Epsilon.epsilonPatch` proves `EpsilonPatchStatement`, the gluing step and the
uniqueness in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4, p. 977. Its two conjuncts are `patch` and
`detection`. Both use `OrbitalChart.eval_component` and
`OrbitalChart.eval_ofCompact` from the module `OrbitalExtensionProof`.

## Regular evaluations near a class

`eval_mem_supportedOn` shows that the orbital evaluation at a regular index `i`
with `p i ∈ U` lies in `supportedOn A p U`. Indeed it annihilates every compact
class vanishing near `p i`, since such a class vanishes at `i` itself. Then
`regular_near` turns an eventual identity on `equisingularNear A p {y} E` into an
identity at the indices of `V` whose parameter lies in a neighborhood of `y`. It
uses the description of `nearClasses` by neighborhoods in
`Weighted.OrdinaryShalikaLaws` and the hypothesis
`regularSpan V ≤ supportedOn A p E`.

## Cutting off and adding up

`Parameters.cut` multiplies a Schwartz–Bruhat representative of a compact class
by the indicator of the inverse image of a clopen set `S` under the continuous
invariant. By the fibre condition of `Parameters`, the orbital value at `i` is
unchanged if `p i ∈ S` and is zero otherwise. `Parameters.combine` proceeds by
induction on a finite set of parameters. Suppose that on each clopen set
`S y` a compact class `c y` gives a function `F` at the indices of `V`. Then a
compact class gives `F` at the indices of `V` over the union and zero at the
other indices of `V`. At each new parameter it adds the cutoff of `c y` minus
the previous sum.

## The patch

In `patch` write $F(i)=D(\delta_i)-\delta_i(x)$ for the residual value at a
regular index, where $\delta_i$ is the compact and $\delta_i(x)$ the almost
compact orbital evaluation. Near each $y$ the hypothesis gives a compact class
$\varphi$ representing `D` on equisingular distributions near `y`, and
`regular_near` gives $D(\delta_i)=\delta_i(\varphi)$ at the indices of `V` over a
neighborhood of `y`. This is shrunk to a clopen neighborhood on which the height
is constant, using zero-dimensionality of `Y` and local constancy of the height.
By `eval_component` and the factorization of the regular heights through
`height`, the component of $x$ at the height of $y$ gives $\delta_i(x)$ there.
The difference of the two compact classes therefore gives $F$ on `V` over that
clopen set. Finitely many of these clopen sets cover the compact set `K`, and
`Parameters.combine` yields a compact class `d` equal to $F$ at the indices of
`V` over their union and zero at the others. For an index outside the union the
parameter is outside `K`, where $F$ vanishes by hypothesis. By
`eval_ofCompact`, the class `x + ofCompact d` represents `D` at every index of
`V`.

## Uniqueness

`detection` shows that two almost compact classes agreeing at the indices of `V`
are equal. Fix an index $i$. By `eval_component`, the compact component of the
difference at the height of $i$ vanishes at the indices of `V`. Local detection
at the parameter `p i` places this component in the locally vanishing subspace
there, so its value at $i$ itself is zero. Again by `eval_component`, this
value is the value of the difference at $i$. Separation in the almost compact
quotient, from `SimultaneousTransfer.QuotientStatement`, finishes the proof.
