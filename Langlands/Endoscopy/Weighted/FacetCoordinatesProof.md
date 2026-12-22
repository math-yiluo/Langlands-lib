# Tame coordinates of rational Lie vectors

`Langlands.Endoscopy.Weighted.Facet.coordinatesStatement` proves
[`CoordinatesStatement`](FacetDescent.md): if a chart `C` realizes a
transport `t` (`Chart.Realizes` in [`FacetChart`](FacetChart.md)), then
`C.Coordinates` (in [`FacetReduction`](FacetReduction.md)) is nonempty.

Write $K$ for the separable closure of $F$ and $E\subseteq K$ for the tame
field `B.tameField`. The chart supplies a $K$-linear isomorphism
$$
  \texttt{C.expand} : \operatorname{Hom}_{\mathbb Z}(X^*,K)\times K^{R}
  \xrightarrow{\ \sim\ } \mathfrak g(K).
$$
For a rational Lie vector $X\in\mathfrak g(F)$, let $\Phi(X)$ be the preimage
under `C.expand` of its extension `GeometricLie.extend K C.G X` to $K$.
The proof shows that every toral and root coordinate of $\Phi(X)$ lies in $E$.
The coordinates are then $\Phi(X)$ with codomain restricted to $E$.

## Galois elements fixing the tame field

`trivialOperator` is the tame operator whose residue automorphism and whose
family of roots of unity are both trivial. `trivialOperator_realizes` checks
the two clauses of `TameOperator.Realizes` for the identity of $E$, taking
$y=x$ in the first clause and $u=1$ in the second. Consequently
`realizedBy_of_fixes` shows that the trivial operator is realized, in the
sense of `TameOperator.RealizedBy`, by every $\sigma\in\operatorname{Gal}(K/F)$
fixing $E$ pointwise.

Let $\sigma$ be such an element. `smul_expand` proves
$$
  \sigma\cdot\texttt{C.expand}(x,z)=\texttt{C.expand}(\sigma\circ x,\ \sigma\circ z)
$$
for all $x\in\operatorname{Hom}_{\mathbb Z}(X^*,K)$ and $z\in K^{R}$, where
the action on $\mathfrak g(K)$ is the coefficient action
`GeometricLie.coefficient`.

* **Toral part.** Let $w$ be `t.weight` of the trivial operator. The
  `tangent` clause of `Chart.Realizes` at $\sigma=1$ gives
  $\texttt{C.expand}(x,0)=\texttt{C.expand}(x\circ w^{-1},0)$, so
  $x\circ w^{-1}=x$ by injectivity of `C.expand`. The same clause at $\sigma$
  gives $\sigma\cdot\texttt{C.expand}(x,0)=\texttt{C.expand}(\sigma\circ x\circ w^{-1},0)
  =\texttt{C.expand}(\sigma\circ x,0)$. The argument needs only $x\circ w^{-1}=x$,
  not $w=1$.
* **Root part.** The `roots` field of the chart writes
  $\texttt{C.expand}(0,z)=\sum_a z_a\,\texttt{C.root}\;a$. The coefficient
  action of $\sigma$ is the $\sigma$-semilinear map `lieKernelMapLinear`
  (`smul_eq`), so it sends this sum to $\sum_a\sigma(z_a)\,(\sigma\cdot\texttt{C.root}\;a)$.
  The `tame` clause of `Chart.Realizes` gives $\sigma\cdot\texttt{C.root}\;a=\texttt{C.root}\;a$.
  The result is $\texttt{C.expand}(0,\sigma\circ z)$.

The two parts are combined by additivity of `C.expand` and of the action.
The `torus` and `multiplier` clauses of `Chart.Realizes` are not used.

## Descent of the coefficients

The extension of a rational vector is fixed by all of
$\operatorname{Gal}(K/F)$; this is the defining property of
`GeometricLie.extend`. Hence, for $\sigma$ fixing $E$, `smul_expand` and
injectivity of `C.expand` show that $\sigma$ fixes every coordinate of
$\Phi(X)$. Since $K/F$ is Galois, the infinite Galois correspondence
(Mathlib's `InfiniteGalois.fixedField_fixingSubgroup`) identifies $E$ with
the fixed field of its fixing subgroup. So every coordinate of $\Phi(X)$
belongs to $E$.

The map $\Phi$ is additive, being the composite of the additive map
`lieKernelMapLinear C.G (Algebra.ofId F K)` with the inverse of `C.expand`.
Restricting its codomain to $E$ gives an additive map
`RationalLie.Space C.G →+ ToralPoint D B.tameField × (R → B.tameField)`.
Including its values back into $K$ (by `B.geometricPoint` on the toral part
and by the inclusion on the root part) recovers $\Phi(X)$. Applying
`C.expand` then gives the extension of $X$, which is the field `spec` of
`Chart.Coordinates`.

## Origin

The argument is ordinary Galois descent: a vector whose coefficients in a
$K$-basis are invariant under $\operatorname{Gal}(K/E)$ has coefficients in
$E$, for any intermediate field $E$ of the Galois extension $K/F$. Here the
basis is the split chart of `FacetChart`, and the invariance under
$\operatorname{Gal}(K/E)$ comes from the `tangent` and `tame` clauses of
`Chart.Realizes`. The statement and its role in the Lie quotient comparison
of Waldspurger, *Endoscopie et changement de caractéristique*, §2.3,
Lemma 2.3.2, are described in [`FacetDescent`](FacetDescent.md).
