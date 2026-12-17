# An affine presentation of the cameral root conditions

`Langlands.Ngo.cameralRootOpen` proves `CameralRootOpenStatement`.
It gives the open subgroup of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Definition 2.4.5 and Lemma 2.4.6 (pp. 35–36), in the split setting of
`Langlands.Ngo.CameralRootOpen`. The construction works for every given
`Cameral.FixedModel` under the hypotheses of the statement. The proof uses
an explicit pair of equations for each root.

## From reflection loci to equations

Write $R$ for `toralInvariants k P` and $B$ for `toralAlgebra k X`.
For an $R$-algebra $A$ and an equivariant character map $\chi$ over $A$,
work in $B\otimes_R A$. For a root $\alpha_i$ let $x_i$ be its linear form
on the cover and $a_i=\chi(\alpha_i)$ its value as a unit. The reflection
$s_i$ acts trivially modulo $x_i$ by `line_dvd_sub`, which extends
`ToralWeyl.root_dvd` by tensor induction. Equivariance gives
$s_i(a_i)=a_i^{-1}$. Multiplying $a_i-s_i(a_i)$ by $a_i$ therefore gives
`line_dvd`, so we can choose $d_i$ with

$$x_i d_i=(a_i+1)(a_i-1).$$

By `reflectionFixed_iff`, the geometric fixed locus is where $x_i$ vanishes.
By `mem_rootPoints_iff`, the root condition excludes $a_i=-1$ there.
Thus `mem_iff` identifies the subgroup by the condition that $x_i$ and
$a_i+1$ generate the unit ideal for every $i$. Indeed, a proper ideal
lies in a maximal ideal, whose residue field embeds in its algebraic closure
(`coprime_iff`). Good characteristic makes $2$ a unit for each root
(`two_unit`), so this use of invertibility imposes no condition when the
root set is empty.

## A smooth affine presentation

Over a ring $E$ with the displayed identities and the indicated invertibility,
`exists_chart` adjoins variables $y_i$ subject to

$$x_i y_i=a_i-1,\qquad (a_i+1)y_i=d_i.$$

In any $E$-algebra a solution implies coprimality since
$(a_i+1)-x_i y_i=2$. Conversely, if $u x_i+v(a_i+1)=1$, the element
$u(a_i-1)+v d_i$ solves both equations. The same Bézout identity forces
uniqueness because both $x_i$ and $a_i+1$ annihilate the difference of two
solutions. In particular, the argument allows zero divisors in the test ring.

The quotient of the polynomial ring is finitely presented since the root set
is finite. For a square-zero ideal, every map to a field kills the ideal.
Hence coprimality in the quotient lifts to the ring by `coprime_lift`.
The formula gives a lift of the solution, and uniqueness ensures that it
reduces to the prescribed solution. This proves formal smoothness and thus
smoothness.

## Restriction and the actual inclusion

Take an algebra $D$ corepresenting the fixed functor and use its universal
point. After interchanging tensor factors the equations are over
$E=D\otimes_R B$, finite free over $D$ by `toralCoverFree` and base change.
`restrict_chart` takes the Weil restriction of the affine presentation along
$E/D$. It is smooth because $E$ is finite projective over $D$, and the
adjunction preserves uniqueness of lifts. Thus the coordinate map $j$ from
$D$ to the resulting algebra $W$ is a ring epimorphism. Its spectrum is a
flat monomorphism locally of finite presentation, hence an open immersion
(`open_of_unique`).

For $f\colon D\to A$, `coprime_baseChange` identifies the specialization
in $E\otimes_D A$ with the change of coefficients to $B\otimes_R A$.
Consequently `exists_presentation` shows that $f$ factors through $j$ exactly
when its fixed point belongs to the root subgroup. The factor is unique,
and `pointEquiv` and `corep` give the natural bijection between maps from
$W$ and subgroup points.

Finally `exists_model` obtains $D$ from `AffinePointComparison.presentation`
of the given fixed group and uses its point isomorphism to identify the fixed
functor. `Corepresented.commGroupScheme` gives the group on $\operatorname{Spec} W$,
and `comparison` identifies its affine points as groups with `rootFunctor`.
The natural inclusion induces a group-scheme map whose coordinate map is $j$
by `corep_id` and `Corepresented.groupSchemeMap_hom`. Composing with the
presentation isomorphism gives the required open immersion into the original
group. `Corepresented.groupSchemeMap_affinePoints` and
`AffineCorepresentation.affinePointsEquiv_eq` verify `incl_app` on every
test algebra.
