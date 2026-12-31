# Correcting a lift on every inducing class

`ParabolicShiftStatement` is a comparison of the two factors in a normalized
parabolic operator. It is derived for the ordinary Whittaker equation in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Theorem 1.8.1(1), p. 27, and its use in Appendix D.2, pp. 181–182.
The lift and extension conventions come from §§1.7 and 1.10, pp. 23–24
and 29–30. The formulation in `ParabolicModel` permits a proper induction
with non-self-dual GL blocks. For example, the change of lift can insert a
residual involution before comparing the extension with a tensor product.

Let $A$ be a parabolic model for a locally compact nonarchimedean group $G$
with topological Levi group $M$. Write $i$ for the section into the parabolic,
$x$ for a lift and $a$ for its action on $M$. Take $m\in M$ of finite order.
There is a single lift $y$ with representative $i(m)x$ and action
$t\mapsto m a(t)m^{-1}$. For every inducing representation $\pi$ and
operator $T$ at $x$, there is an operator $R$ at $y$ with the following
properties.

* Its extension is $\pi(m)E$ for the extension $E$ of $T$.
* Its normalized operator takes the value $\pi(a^{-1}(m^{-1}))v$ wherever
  the normalized operator of $T$ takes the value $v$ on that section.
* Its self-intertwiner on normalized induction equals that of $T$.

These formulas come from transport along inner conjugation. Applying $E$
to the new normalized value moves the inverse factor through $E$, where
it cancels against $\pi(m)$.

## Regular charts and the unpaired operator

Assume also a measurable space on $G$ and second countability. Fix an open
subgroup $H$, Whittaker data $(U,χ)$ on $G$ and $(N,ξ)$ on $M$, and the
Boolean `two` used by `InducedRestriction.Comparison`.
`InducedRestriction.ShiftChart` requires data only when the inducing
Whittaker space is nontrivial. In this case it asks for a generic
realization of the original normalized operator and `ArthurOperatorData`
for a monoid of lifts using the very same family of standard operators.
One monoid element gives the original lift and its scalar. The lift
corrected on the left by the image of $m$ in this realization has a
`ShiftedCharts` comparison with translation parameter $1$ for some signed
permutation. Thus the chart includes the regular section, Jacquet integral
and local factor comparisons of `ArthurBranchesStatement`. The long
representative must lie in $H$ when `two` is true. In the other case
it may lie anywhere in $G$.

Under this hypothesis $R$ satisfies `InducedRestriction.Comparison`, the
input in `MixedLevi.InducedSource` for the unpaired operator. The comparison
uses all nonzero inducing forms on a common cell in the full case and a
nonzero form on a cell with long representative in $H$ in the two-coset
case. The change in normalized section values is what allows one to reuse
the standard operator family here. The pullback parabolic is unchanged
and the positive half modulus on the image of $m$ is trivial by finite
order. This result does not construct the regular charts or assert the
character identity determining $E$.
