# Interpolating on central translates of singular fibres

In Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 27–29, the two terms on the right of (3.1) take arguments
with a prescribed central character. The following interpolation lemma
is a step toward testing such a functional on a finite collection of
semisimple fibres. It applies to singular distributions and requires no
orbital germ expansion of the functional.

For a source Levi, `twistClass z` is the pullback by multiplication by
$z$ on compact invariant orbital classes, scaled by $\zeta(z)$. Thus
`TwistInvariant` for a linear functional $W$ on distributions says that
on each semisimple fibre its value on the translated distribution changes
by $\zeta(z)^{-1}$ before this scaling. The hypothesis concerns all
distributions supported on a single fibre. `twist_supported` uses
`central_parameter` to identify the translated fibre.

Choose finitely many points $x_i$ and for each a compact set $K_i$ in the
specified centre. `TwistInvariant.interpolate` produces **one** compact
orbital class $u$ satisfying
$$
d(\operatorname{twistClass}(z)u)=W(d)
$$
for every $z\in K_i$ and every $d$ supported on the parameter fibre of
$x_i$. The class may depend on the finite family and the compact sets.

The proof uses `glueEvaluations` with label the parameter of $z x_i$.
These labels lie in a finite union of compact images. On each label a
clopen parameter cut acts by the corresponding indicator, by the germ
description of singleton support. At a fixed parameter $c$,
`fibre_representative` realizes $W$ there by finite-dimensional duality
on the quotient of tests by vanishing near $c$. The finiteness hypothesis
is part of `SourceHeight`. An empty fibre supports only zero.

The same representative works near $c$ on the indicated translates.
Indeed, its normalized pullback is locally constant in $z$ by the open
level of a test representative and smoothness of the character. For each
$i$ the translates in $K_i$ where some required equality fails therefore
form a compact subset. The union of their parameter images is closed and
misses $c$ by the translation law. Its complement supplies the common
neighbourhood needed for gluing.
