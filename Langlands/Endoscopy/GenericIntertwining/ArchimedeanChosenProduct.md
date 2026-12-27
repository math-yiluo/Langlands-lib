# Products of smooth normalized operators with chosen representatives

This is the operator calculation of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (pp. 25–26), using Appendix A.6 (pp. 151–156;
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), in the
common-source model of `ArchimedeanIntegralSystem`. The proof uses exact
ratios first and inserts the discrepancy between the exact and chosen
product representatives at the end. Thus it combines the scalar relation
of Lemma A.6.1 with the gallery law rather than commuting an independently
specified same-Levi integral past each individual translation.

Fix a common source $S$ and inducing Hilbert data $\sigma$. Write $T_{ij}(t)$
for `Normalization.system.op i j t` on the common split dual, the normalized
smooth ratio operator without the additional lift multiplier. The lift with
representative $a_j a_i^{-1}$ goes from label $i$ to label $j$. The label
`atLift` specifies a compact lift to a fixed target, and `j.follow b hb`
appends the exact lift `b`, so its ratio from $j$ is `b` (`ratio_follow`).
Using a label with identity lift for $i$ recovers the representatives of
the first and second operators in the source parabolic's coordinates.

## Changing the representative at the endpoint

Let $a,b$ be lifts from $S$ to the same target pair, with $b=az$ at the
level of representatives. `RightDefect σ a b` supplies $z$ in the zero
Levi of $S$ and a unit $c\in\mathbb C^\times$ for which
$\sigma(z^{-1})v=cv$. The labels of $a$ and $b$ belong to the same chamber:
`RightDefect.same` applies `Product.split_eq` with the identity as first
lift, so their split maps agree. Their ratio has representative
$a z a^{-1}$, the target zero Levi element `a.levi.symm z`.
`RightDefect.transport_apply` evaluates `chamberTransport` at this element;
right equivariance converts it to multiplication by $c$ on the section.
`RightDefect.cast` divides by $c$ and leaves every section unchanged,
identifying the model for $a$ with the model for $b$ (`cast_apply`).

## The product, the identity and the inverse

For labels $i,j$, put $A=\mathrm{atLift}(a)$ and $B=\mathrm{atLift}(b)$.
The three physical operators use the ratios $i\to j$, $j\to A$ and
$i\to B$. The first two representatives multiply to the exact ratio
$i\to A$. Denote the three multipliers by $\kappa_1,\kappa_2,\kappa$.
`Normalization.product_of_defect` proves
\[
  \kappa T_{iB}=
    \mathrm{cast}\circ(\kappa_2 T_{jA})\circ(\kappa_1 T_{ij})
  \quad\text{if}\quad \kappa_1\kappa_2=\kappa c.
\]
It only requires regularity of the three physical ratios at $t$ and applies
on all smooth sections. The proof extends the equal-chamber pair $A\to B$
by its entire translation and uses `Normalization.product_three` to give
$T_{iB}=C_{AB}T_{jA}T_{ij}$. It then uses $C_{AB}=c\,\mathrm{cast}$ and
compares the two composites. `product_of_factors` supplies the scalar
identity by `liftScalar` for compatible dual-weight and reduced-root data
whose comparison character at the discrepancy is $c$.

`Normalization.withMultiplier` gives the corresponding families with the
same regular domains (including imaginary twists) when the scalar
multipliers are holomorphic on the entire common dual. It uses the tested
meromorphic families of `RegularSystem`; continuity at regular points is
checked in the smooth derivative coordinates. `withMultiplier_identity`
uses multiplier one on the diagonal. `inverse_of_defect` applies the
product with $B=i$ and $\kappa=1$: in the extended system the diagonal is
entire. Regularity is required only of the two physical factors. The result
is the inverse identity after the same identity cast; the statement applies
with the roles of the endpoints reversed as well when the corresponding
reverse data are supplied.

## Scope

The `IntegralSystem`, compact labels, scalar action and factor comparison
are inputs. The module does not construct the classical group data, compare
the ratio continuations to a different measure normalization, or identify the
multipliers with the paper's epsilon and lift factors. It proves the
operator algebra once those identifications hold, independently of any
local intertwining relation.
