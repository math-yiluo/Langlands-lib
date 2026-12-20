# Coordinate reduction for Lie facets

Write $P$ for a `TameGrading` and $C$ for a `Facet.Chart`. A
`Chart.Coordinates` is an additive map on $\mathfrak g(F)$ taking values
in the split coordinates over the framed tame field. The equation `spec`
requires that including the coefficients into the separable closure and
applying `C.expand` recovers the extension of the original vector.

Let $X$ have coordinates $(H,(x_a)_{a\in R})$. Put $d_a=d-v(\alpha_a)$.
The module defines two additive subgroups of the rational Lie algebra.
Membership in `lattice` means
$$
  \operatorname{val} H(\chi)\ge d\quad(\chi\in X^*),\qquad
  \operatorname{val} x_a\ge d_a\quad(a\in R).
$$
`strict` uses strict inequalities throughout. These bounds include every
toral direction, also when $R$ is empty. The additive map `leading` reduces
the character evaluations at $d$ and the root coefficients at $d_a$.
The kernel criterion `leading_zero_iff` follows by applying
`GradedField.ker_reduce` to each coordinate. The strict subgroup lies in
the lattice by weakening the bounds.

For common transport $t$ the additive subgroup `t.grade v d` of `Residues`
is independent of the local field. Its elements $(Y,(z_a))$ solve
$$
  Y(\tau\chi)=\tau_d Y(\chi),\qquad
  z_{\tau a}=u_{\tau,a}\tau_{d_a} z_a
$$
for every tame operator. Here $\tau_b$ is `TameOperator.onGrade` at the
indicated depth $b$. If a cut has denominator divisible by the residue
characteristic, its component must be zero. The additive equations and
these vanishing conditions are preserved under sums and negatives.

Given the inclusion of the range in this subgroup, `reduce` restricts
the codomain of `leading`. Its kernel criterion follows by subtype
extensionality. Under equality of the range with the subgroup,
`reduce_surjective` takes a witness from the range and `quotient` identifies
the quotient by the strict subgroup with the common grade by the first
isomorphism theorem. Existence of tame coordinates, equality of the range,
and finiteness of the grade are separate mathematical assertions.

## Origin

Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`
§2.3, in particular Lemma 2.3.2, uses the filtration by affine roots and
the initial coefficients on its associated graded. These definitions write
the bounds before taking rational points and impose descent on the residue
coordinates. For a fixed position, `Facet.Transport.Position` says that
$d_a$ plus the multiplier valuation is $d_{\tau a}$. This explains the
source depth in the second equation and the extra unit from the normalizer
action of `waldspurger-2009-changement-integrales-ponderees` §§1.2–1.5.
