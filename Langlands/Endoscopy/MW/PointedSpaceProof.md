# Proof of the rational-origin comparison

`pointedSpace` proves `PointedSpaceStatement`. Write $\beta=\operatorname{Int}(b)\theta$.
On any test scheme $T$, the value of $\beta$ is conjugation of $\theta(x)$
by the constant point $b_T$. In the new chart, $x\mapsto x b_T$ therefore
intertwines both actions, with inverse $p\mapsto p b_T^{-1}$. Naturality
uses pullback of multiplication and of $b_T$. Injectivity of the rational left
chart identifies the bitorsor adjoint with $\beta$ on rational points.

For finite outer order, `adjointPower.exists_inner` supplies a positive power
which is geometrically inner. Induction commutes the power with base change.
Applying the same argument at $b^{-1}$ returns to $\theta$. For a central
point $z$, cancel $b_T$ in the equation $b_T\theta(z)=z b_T$ to compare
fixed points. A rational fixed central point acts trivially by twisted
conjugation, so equivariance gives $f(x)=\omega(z)f(x)$. If $\omega(z)\ne1$,
cancellation forces $f(x)=0$.

The multiplication law for inner automorphisms identifies the automorphism
at $p$ in the new chart with that at $p b$ in the old one. This preserves
the Borel pair criterion and gives the same representing subgroup for a
regular model, in both directions. Equivariance and cancellation of $b$
give the rational centralizer and conjugacy comparisons. For the ordinary
automorphism the right action reduces to ordinary multiplication.

For stable conjugacy the proof compares the neutral parts on geometric
points. The same connected scheme, sections and family of centralizing
elements witness membership after changing origin. Indeed the equation for
the family is carried to the other one by multiplying by $b_T$. The fixed
center comparison then identifies the generated subgroups, so the same
geometric conjugators satisfy the Galois condition in both charts.
