# Positive support and radical lifts in an apartment

`Langlands.Endoscopy.Weighted.Facet.radicalSupport` proves
[`RadicalSupportStatement`](FacetRadical.md). Fix a chart $C$ with coordinates
$f$ and a rational cocharacter $\nu$ satisfying `C.InApartment ν w`. Put
$K=F^{\mathrm{sep}}$ and $m_a=w(\alpha_a)$ for $a\in R$.

## Comparing weights

`Chart.adjoint_point_expand` computes the adjoint action of `C.point h`
in `C.expand`. Conjugation by the chart element cancels against its inverse,
and `Lie.kernelBaseChangeLinearEquiv_adjoint` carries the calculation back
to the pinned group over $K$. The torus fixes its tangent vectors by
`Ngo.toralVector_fixed`. Each `C.raw a` belongs to the weight space of
`C.L.weight` applied to $\alpha_a$, so the action multiplies the corresponding
coordinate by that character evaluated at $h$.

Suppose $X$ belongs to the rational weight space of the power character
$u\mapsto u^n$ for $\nu$. Write $(H,z)$ for its coordinates embedded in
$K$. For every $u\in K^\times$, use `InApartment` to express $\nu(u)$ as
`C.point h`. Comparing the adjoint action just computed with the weight
equation evaluated over $K$, `Chart.Coordinates.spec` and injectivity of
`C.expand` give
\[
   (H,(u^{m_a}z_a)_a) = u^n (H,z).
\]
A nonzero coefficient would allow cancellation. Since $F$ and hence $K$
are infinite, `splitTorus.eq_zero_of_forall_units_zpow_eq_one` shows that
integer powers agreeing on every unit have equal exponents. Thus
`support_of_weight` gives $H=0$ if $n\ne 0$ and $z_a=0$ if $m_a\ne n$.
Using the power characters retains the full integer weights in positive
characteristic.

## Rational projection and reduction

`LeviKillingPairing.range_unipotentHom` identifies the actual tangent image
of the dynamic radical with the sum of the rational weight spaces for
$n>0$. By induction on this sum, `support_of_mem_radicalLie` shows that
the toral and nonpositive coordinates of every radical vector vanish.

By `Lie.iSup_weightSpace_powerHom_eq_top`, the weight spaces for all
integers span the rational Lie algebra. On a summand with $n>0$ take the
vector itself, and on one with $n\le 0$ take zero. The latter choice
preserves all positive coordinates by `support_of_weight`. Adding the
witnesses in the induction gives `exists_radical_projection`. For a vector
already supported on positive roots, the projected and original vectors
agree in every coordinate. Extension of Lie vectors to $K$ is injective, so
`coords_injective` and `mem_radicalLie_iff` give the converse inclusion.

For a depth lattice, reduction carries the zero coordinates to zero.
Assume the range of `f.leading v d` equals `t.grade v d`. Given an element
of `t.radical w v d`, choose an ambient lift by `reduce_surjective` and
project it to the rational radical. Each coordinate is either unchanged
or zero, so it still satisfies its valuation bound. The positive residues
are unchanged, and the remaining residues vanish in both the projection
and the given element. This proves `image_reduce_radical`.

## Relation to the radical quotient

Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §4.1, p. 1776, identifies the quotient of the radical
lattice by its strict part with the intersection of the grade and the
residual radical. Section 5.3, p. 1791, sums over such an intersection in
the Levi algebra. The theorem proves the image equality in the supplied
chart under the ambient range hypothesis. The kernel on that lattice is
given by restricting [`reduce_zero_iff`](FacetReduction.md). The finite
average and its measure factor lie outside this statement.

The source is `waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
