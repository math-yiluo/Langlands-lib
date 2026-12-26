# The least standard degree of a mixed parameter

`Index.least_mixed_degree` proves that the least standard degree of a
parameter which is neither tempered nor co-tempered is **four**. This is
a deduction from the two special linear factors in the nonarchimedean
source of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.5. It applies
with an arbitrary topological Weil input in `Classification.StandardDegree`.
The proof does not require a packet table or any classification hypothesis.

## Commuting actions

Take a primitive cube root $z$ in $\mathbb C$ and set
$t=\operatorname{diag}(z,z^{-1})$. The matrix with rows $(0,-1)$ and
$(1,0)$ conjugates $t$ to its inverse. If the image of $t$ is central
in the image of a homomorphism out of $\mathrm{SL}_2(\mathbb C)$, then
that homomorphism is trivial. Indeed, every upper transvection with entry
$c$ is a commutator of $t$ with the upper transvection of entry
$c/(z^2-1)$. The same Weyl matrix carries the upper transvections to the
lower ones, and the two families generate by `Matrix.SL2.transvection_induction`.

For two commuting actions on $\mathbb C^n$, suppose the first sends
$t$ to a nonidentity operator. Its images of $t$ and the Weyl matrix
satisfy `CubicPair`. For $n\leq 3$, `CubicPair.centralizer` implies that
the second action has commutative image. The preceding transvection argument
makes that action trivial. If the first sends $t$ to the identity, the
same argument makes the first action trivial. `CubicPair.dichotomy` uses
no regularity hypothesis on either homomorphism.

## Parameters

Restrict a representative to its Arthur and Deligne factors. They commute,
so in degree at most three either the Arthur action is trivial, giving
temperedness, or the Deligne action is trivial, giving co-temperedness by
`Index.coTempered_iff_deligne`. Thus `LocalSystem.mixedInput_of_le_three`
discharges the mixed branch throughout this range. The direct sum of the
two standard planes for split $\mathrm{SO}_5$ in `Classification.MixedPlane`
provides the witness for sharpness. Each factor acts nontrivially even
after changing the representative of that parameter.
