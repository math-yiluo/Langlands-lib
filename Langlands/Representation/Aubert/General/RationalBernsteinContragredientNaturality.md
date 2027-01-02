# Natural commutation of Bernstein duality with the smooth dual

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinContragredientNaturalCommutationStatement`
concerns a connected reductive group $G$ over a nonarchimedean local field
$k$. Fix a maximal split torus $T$ in $G$. Let $C$ be the category of all
finite-length smooth complex representations of $G(k)$, with carrier
universe `max (u+1) v` for `k : Type u`.

Write $V:C^{\mathrm{op}}\to C$ for the smooth contragredient, the inverse
of `rationalFiniteLengthContragredientEquivalence`. Write $B$ for
`rationalBernsteinAction`, the finite biproduct of regular Ext functors
from degree zero through the split rank of $T$. The binder
`hfin : RationalRegularExtFiniteLength hG` supplies the finite-length
property required to define this action with values in $C$. The statement
is uniform in this witness. The assertion of finite length itself is
`RationalRegularExtFiniteLengthStatement`.

The conclusion is a natural isomorphism between covariant endofunctors of
$C$ with components
$$
 B(X^\vee)\simeq B(X)^\vee.
$$
In Lean the left composite starts with the functor of the smooth-dual
equivalence, and the right composite starts with `B.rightOp`. In
particular this compares the maps on every intertwiner, including those
between nonsimple objects.

## Origin and dependence

This is the connected case of the assertion of Cheng–Kaletha, *The Aubert
and Bernstein involutions for disconnected groups*,
`cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§3.8, Proposition 3.8.3, pp. 42–44. The functor comparison in §3.8
suggests a deduction in the following direction. Writing composition
right to left, $B\simeq A V$ gives $B V\simeq A V V$ and
$V B\simeq V A V$. An independent natural commutation of $A$ with $V$
identifies the middle expressions, using the same finite-length duality
on both sides. This direction does not use commutation of $B$ to obtain
commutation of $A$. The natural isomorphism need not implement a
prescribed comparison on parabolic induction.
