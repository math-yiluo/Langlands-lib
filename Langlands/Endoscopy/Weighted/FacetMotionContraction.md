# The ambient Lie lattice and bounded powers

Assume `WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`,
with `C₀.NormalizedBy W` and `C₀.Restricts C h j`. Under these hypotheses
`originLieRestriction` proves preservation of the ambient origin lattice.
Write $A(x)$ for the ambient adjoint action of a point $x$ integral in the
subgroup. The argument uses the origin model of the subgroup alone.

Fix a scalar $c$ with $|c|>1$. The set `MotionIntegral.contracted` selects all ambient root vectors $e_a$ such
that $A(x)(c e_a)$ lies in the ambient lattice. There are no such subgroup
roots because the bound on the subgroup Lie algebra is preserved. If a
selected root plus a subgroup root is a root, it is selected too. Bracket
the scaled vector with the subgroup root vector. Normalization gives bracket
closure at depth zero by `SubsystemMotion.splitBound_lie` and the unit structure
constant given by `SubsystemMotion.unit_triple`. This proves `contracted_closed`.

`ClosedRoots.act_root` gives invariance of the span of these root lines.
The scaled action $c A(x)$ takes integral vectors of that span to integral
vectors in it. Indeed the root coordinates are integral, so this follows by
summing the scaled actions on the individual roots. Starting at any selected
$e_a$ and iterating gives integral vectors $X_n$ in the span with

$$ A(x^{-n}) X_n = c^n e_a. $$

The $a$ coordinate of the left side is bounded independently of $n$.
`bounded_root_sum` uses `bounded_act` on each of finitely many root vectors,
the ultrametric inequality and integrality of all negative powers of $x$ in
the subgroup. The right side contradicts this bound. Hence `scalar_integral`
says that a scalar whose multiple of a root vector has integral image must
itself be integral.

Finally, if $X$ is integral, apply the projections for the lattice pulled
back by $A(x^{-1})$ to $A(x)X$. Its toral component is integral by the
common torus computation. The preceding scalar test for $x^{-1}$ gives
integrality of each root coefficient. Applying the argument also to the
inverse proves equivalence. `originIntegralRestriction` combines this with
the character comparison via `originIntegralRestriction_of_lie`. Thus, for
any two compatible charts as above with origin models, a point in the
subgroup is integral if and only if its image is integral in the ambient
group. The forward implication uses the lattice computation and the
character bounds on integral points. In the reverse direction the ambient
bound restricts to the subgroup Lie algebra, and `integral_of_image`
provides integrality in the smaller model.
