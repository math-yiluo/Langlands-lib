# Proof of the change of lattice for coroot denominators

`Langlands.Stabilization.Local.LatticeDescent.latticeDescent` proves
[`LatticeDescentStatement`](LatticeDescent.md). The statement isolates the
algebraic step of the comparison of spectra for two height lattices in
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.3.6–7, printed pp. 965–968 (source identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`). The proof below is the
one implemented in Lean.

## Separating exponents outside the target

Write $\Lambda$ for the target lattice and $\Gamma$ for the source. Since
$\Lambda$ is full, it is the integer span of a real basis $b$.
`coordinate_period` shows that $2\pi$ times each dual coordinate of $b$ is a
period of $\Lambda$, by induction on membership in the integer span. If all
these periods acted trivially on the monomial of $x$, the kernel of the
complex exponential would force every coordinate of $x$ to be an integer,
and expanding $x$ in the basis would put it in $\Lambda$. So `separate`
supplies, for each $x\notin\Lambda$, a period $\mu$ of $\Lambda$ with
$\exp(i\mu(x))\ne 1$.

## Projecting the numerator

`point_shift` shows that translating a parameter by $i\mu$ for a period
$\mu$ of $\Lambda$ does not change the corresponding point of the torus of
$\Lambda$. Hence every `Step` fixes lifts of functions on that torus
(`project_fix`), and `project_append`, `project_add` and `project_smul`
record that the operations compose along lists and are linear. The lift of
the monomial of $x\in\Gamma$ is an eigenfunction of translation by any
parameter $u$, with eigenvalue $\exp(u(x))$; `project_eigen` shows that this
survives any sequence of steps.

`regular_span` places the regular algebra of $\Gamma$ inside the linear span
of its monomials, using their multiplication law. `regular_project` then
inducts on membership in that span, for an arbitrary list of steps already
applied. A monomial with exponent in $\Lambda$ is the lift of a monomial on
the target torus. For a monomial with exponent outside $\Lambda$, one more
step built from the period of `separate`, with $c=\exp(i\mu(x))$, annihilates
it. For a sum, the list is extended first for one summand and then for the
other; `project_fix` ensures that the second extension does not change the
regular function already reached by the first. Scalar multiples are
immediate. The result is a list of steps carrying the lift of any regular
function on the torus of $\Gamma$ to the lift of a regular function on the
torus of $\Lambda$.

## Enlarging the denominator

For each factor $X^{x}-c$ of $L$, choose $n>0$ with $nx\in\Lambda$ and
replace it by $X^{nx}-c^n$ (`enlarge`, by induction on the list).
`factor` gives the divisibility
$X^{nx}-c^n=(X^{x}-c)\,g$ with $g$ regular on the torus of $\Gamma$, from
`sub_dvd_pow_sub_pow` in the regular algebra. Positivity of $n$ keeps the
new exponent nonzero and on the same coroot ray. `deep_factor` shows that
the deep-shift condition for $(nx,c^n)$ implies the one for $(x,c)$, by
comparing signs after multiplying by $n$ and strict inequalities between
$n$th powers of nonnegative reals. The lifted new denominator equals the
lifted old one times a regular multiplier $d$, so it vanishes wherever the
old one does.

## Conclusion

Multiply the regular numerator of $f$ by $d$ and apply `regular_project` to
the product. The new denominator is a function on the torus of $\Lambda$,
so it is unchanged by every period translation. `project_ratio` uses this
to move the denominator through the list of steps, at every parameter where
it is nonzero, which gives the identity in the conclusion of the statement.
