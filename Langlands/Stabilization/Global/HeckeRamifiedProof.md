# Proof of the localization of the integrated characters of a positive expansion

`heckeRamified` proves [HeckeRamifiedStatement](HeckeRamified.md), the
reduction of the two character identities `SpectralProducts` in the passage
to product characters in Arthur, *The Endoscopic Classification of
Representations*, §3.5, pp. 161–162. The proof is a formal deduction from the
hypotheses of the statement. It uses `HeckeTensorStatement`, to which the
trace basis and linearity laws of the statement are passed unchanged, and the
first clause of the linearity law, that the trace of the zero operator is
zero. No other result is used.

## Central shifts and outside units

Let `M : D.ProductAt τ S` and write $T$ for `finitePlacesIn S`.

- `HeckeData.ProductAt.χ_eq_of_outsideShift`: under `M.CentralUnits`, two
  admissible shifts $z$, $y$ at the same point $x$ (`OutsideShift` at $x$)
  have $\chi(z)=\chi(y)$. The element $zy^{-1}$ of the central subgroup has
  trivial infinite component and trivial components at the places of $T$,
  because $z$ and $y$ do and `infinite` and `atPlace` are homomorphisms. Its
  value is $(xz^{-1})^{-1}(xy^{-1})$ (the `group` tactic), so at a finite
  place $p\notin T$ its component is the product of the inverse of the
  component of $xz^{-1}$ and the component of $xy^{-1}$, both in
  $M.K_p$. `CentralUnits` gives $\chi(zy^{-1})=1$, hence
  $\chi(z)=\chi(y)$.
- `HeckeData.ProductAt.outsideValue_eq`: if $z$ is an admissible shift at
  $x$, the outside value at $x$ is $\chi(z)^{-1}$. The outside value is
  $\chi(z_0)^{-1}$ for the shift $z_0$ chosen in its definition, and
  $\chi(z_0)=\chi(z)$ by the previous item. This is the first assertion of
  the statement.
- `HeckeData.ProductAt.outsideShift_mul`: for $g$ in `M.outsideUnits` the
  predicates `OutsideShift` at $gx$ and at $x$ coincide. The first two
  conditions do not involve the point. For the third, the component of
  $gxz^{-1}$ at $p\notin T$ is the component of $g$, which lies in $M.K_p$,
  times that of $xz^{-1}$, so one lies in the subgroup $M.K_p$ if and only if
  the other does.
- `HeckeData.ProductAt.outsideValue_mul`: hence the outside value at $gx$
  equals the outside value at $x$. This holds whether or not shifts exist and
  does not use `CentralUnits`.
- `HeckeData.ProductAt.represents_invariant`: if `M.Represents f g`, then
  $g$ is `TestAction.Invariant` under `M.outsideUnits`. By the `value` field,
  $g$ is the product of the local tests at the places of $S$ with the outside
  value. For $u$ in `outsideUnits`, the components of $u$ at the places of $S$
  are trivial (`mem_awayKernel`), so the local factors at $ux$ and $x$
  agree, and the outside values agree by the previous item. This is the
  second assertion of the statement; it does not use `CentralUnits`.

## The zero test

`TestAction.act_zero`: for a `TestAction` $R$, the integrated operator of the
zero test is zero. By the `integrated` field, $R.\mathrm{act}(0)\,a$ is the
integral of the zero function.

## Inactive labels

Let $K$ be a localization with `T : K.TensorModel`, and let $X$ assemble to
$Y$. `FamilySystem.PositiveExpansion.Localization.act_inactive` shows that
for a label $\ell\notin$ `K.active` the operator
$(E.\mathrm{rep}\,\ell).\mathrm{act}$ of the component of $Y$ at
`E.coord ℓ` is zero.

- If `E.coord ℓ` lies in `K.U`, the `active` field of the assembly gives a
  `Represents` relation for this component with respect to
  `K.B.target ⟨E.coord ℓ, _⟩`. By `represents_invariant` the component is
  invariant under the outside units of that target. The field `noFixed`
  of `T` says that the representation has no nonzero vector fixed by these
  units, and the second clause of `HeckeTensorStatement` then gives the zero
  operator.
- Otherwise the `inactive` field of the assembly says that the component is
  the zero test, and `TestAction.act_zero` applies.

This is the first conjunct of the second assertion. The `ramified` field of
`SpectralProducts` follows from it: the character is the trace of the zero
operator, which is zero by the first clause of the linearity law.

## Active labels

`FamilySystem.PositiveExpansion.Localization.character_active` proves the
`tensor` field of `SpectralProducts`. Fix an active label $\ell$ and put
$e$ = `K.activeDatum ℓ`, $C$ = `T.C e` and $b=\prod_{v\in S}C.\mathrm{scale}(v)$.
By the `active` field of the assembly and `represents_invariant`, the
component $f$ of $Y$ at $e$ is invariant under the outside units of
`K.B.target e`. The third clause of `HeckeTensorStatement` is applied to the
representation `E.rep ℓ`, the local representations
`(K.P v).rep (K.label ℓ v)`, the outside value of `K.B.target e`, the maps
`K.productPoint T.C ℓ`, the product basis `T.basis ℓ`, the scalar $b$ and the
local tests $g_v$ given by the coordinate of $X_v$ at
`(K.P v).coord (K.label ℓ v)`. Its hypothesis is the identity

$$
f(x)=b\Big(\prod_{v\in S}g_v\big(\mathrm{productPoint}(x)_v\big)\Big)\,u(x),
$$

with $u$ the outside value. By the `value` field of `Represents`, $f(x)$ is
the product over $v\in S$ of the assembled local tests
`K.target v e (X_v (K.loc v e))` at the components of $x$, times $u(x)$. The
field `pull` of `CompactCoordinates` writes each factor as
$C.\mathrm{scale}(v)$ times the coordinate of $X_v$ at `K.loc v e` evaluated
at `C.point v` of the component, and `Finset.prod_mul_distrib` collects the
scalars into $b$. The point `productPoint` is this local point transported
along `K.coordinate ℓ v`. `Localization.eval_cast` identifies the two
evaluations: for an equality $c=d$ of local data, evaluating the coordinate
of $X_v$ at $c$ on the cast of a point equals evaluating the coordinate at
$d$ on the point itself, by substitution of the equality.

The trace formula of `HeckeTensorStatement` gives
$\operatorname{tr}(E.\mathrm{rep}\,\ell)(f)=b\,c\prod_{v\in S}
\operatorname{tr}(K.P_v.\mathrm{rep}(K.\mathrm{label}\,\ell\,v))(g_v)$ with
$c$ the Haar scalar of `T.basis ℓ`. The field `normalized` of `T` says
$b\,c=1$, so the character of $\ell$ at $Y$ is
`K.character (K.label ℓ) X`.

`heckeRamified` assembles these results.
