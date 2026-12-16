# Beauville–Laszlo patching for affine vector bundles

`Langlands.CommutativeAlgebra.BeauvilleLaszlo.VectorBundlePatchingStatement.{u}`
asserts that, for every commutative ring `A : Type u` and every regular
element `f : A`, the canonical restriction functor on finite projective
modules is an equivalence. This file defines the functor and states the
patching theorem. It does not prove the equivalence.

## The two restrictions

Write $B=A[1/f]$, $C=\widehat A$ for the ordinary completion along
$(f)$, and $D=C[1/f]$. The code uses `Localization.Away` twice and
`AdicCompletion (Ideal.span {f}) A`. In the second localization `f` means
its image under the completion map. `toPuncture` is induced by that map,
and `square` proves that the two ring maps from $A$ to $D$ agree.

For any such commutative square, `compareModules` sends $M$ to
$B\otimes_A M$, $C\otimes_A M$ and the canonical isomorphism

$$
D\otimes_B(B\otimes_A M) \simeq D\otimes_A M
  \simeq D\otimes_C(C\otimes_A M).
$$

`overlapIso` uses the inverse and then the forward scalar extension
composition isomorphisms of `ModuleCat`. Its naturality supplies the
commuting square for a linear map. The ambient comma category `Comparison`
has arbitrary comparison maps. The full subcategory cut out by
`patchingDatum` requires that the comparison be invertible and that
both modules be finite projective. An arrow between triples is precisely
a pair of linear maps respecting the identification over $D$.

`finiteProjective_extend` uses preservation of finite generation and
projectivity under scalar extension to restrict this functor to
`restrictBundles`. All the modules have carriers in `Type u`. Both the
source and target use all linear maps. The equivalence therefore includes
unique gluing of compatible morphisms and effectivity up to isomorphism
of each triple. No rank, basis or global trivialization is prescribed.

## Source comparison

* A. Beauville and Y. Laszlo, *Un lemme de descente*, author copy
  `beauville-laszlo-1995-descente`, SHA-256
  `379f4b142b0b00330bbed76a2481ca3baf07403706e40bb37d3b3c24198bf4e8`,
  pp. 1–3, abstract, theorem in the abridged English version, and
  Remark 1. The theorem treats modules regular for $f$ and includes the
  finite projective assertion. On a commutative ring `IsRegular f`
  expresses injectivity of multiplication by $f$. Finite projectives are
  flat, so they preserve that injection. The image of $f$ in the completion
  is regular as well, since $fx=0$ modulo $f^{n+1}$ forces $x=0$ modulo
  $f^n$ by cancellation in $A$. This explains why no extra regularity
  test is imposed on the finite projective over $C$. The source writes
  $C\otimes_A F$ for the first module on the overlap. Because $f$ acts
  invertibly on the $B$-module $F$, this is canonically $D\otimes_B F$.
  The comparison points from the open piece to the completed piece.
* A. Bouthier and K. Česnavičius, *Torsors on loop groups and the Hitchin
  fibration*, `bouthier-cesnavicius-2022-loop-torsors`, SHA-256
  `ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`,
  arXiv copy p. 21, Lemma 2.2.11(a) and beginning of its proof. This
  gives a broader gluing criterion with a comparison of derived
  completions. For a regular element and ordinary completion both
  power-torsion modules vanish, and reduction modulo each positive power
  agrees. The finite projectives satisfy (2.2.11.1) by flatness. The Lean
  statement takes just the finite projective case of the classical square.
  It imposes neither Noetherianity nor flatness of the completion map.
  The torsor equivalence of part (b) is a separate assertion.
