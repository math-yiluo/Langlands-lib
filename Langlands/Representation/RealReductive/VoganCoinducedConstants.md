# Constant coefficients in coinduction

Fix a theta-stable parabolic $Q$ with opposite nilradical $\mathfrak n^-$
and any parabolic pair module $W$. The map `Coinduced.constants` is a
compact Levi equivariant linear section of the counit in the compact
finite model of coinduction. Its image is killed by $\mathfrak n^-$.

The construction uses `complementRestriction` of `VoganOppositePBW`.
On restricting to $U(\mathfrak n^-)$ prescribe the function
$a\mapsto\epsilon(a)x$, where $x\in W$ and $\epsilon$ is the algebra
homomorphism extending the zero Lie algebra map. This uniquely determines
an algebraically coinduced function. The compact Levi preserves the opposite
nilradical, and its action on the enveloping algebra preserves $\epsilon$
by equality on generators. Thus the construction is equivariant. The
resulting functions are compact finite because the input vectors are.

Evaluation at one returns $x$. By `ext_opposite` it suffices to check the
action of an opposite generator in the same coordinates. This action is
right multiplication of the argument by the generator, whose augmentation
is zero. These formulas isolate the constant term for grading calculations.
