# Splitting of the quadratic scalar graph cover of PGL₂ over PGL₂(𝒪)

The module `Langlands.Covering.BrylinskiDeligne.PGL2IntegralSplittingStatement`
defines the proposition `PGL2IntegralSplittingStatement`. It is the
splitting criterion for the double cover of \(\mathrm{PGL}_2(F)\) in the
running example of Gan and Gao. The file states the proposition and does not
prove it.

## Statement

Let `F : Type u` be a nonarchimedean local field
(`IsNonarchimedeanLocalField F`, in an arbitrary universe `u`) with valuation
ring \(\mathcal O\) (`𝒪[F]`) and residue field \(\kappa\) (`𝓀[F]`). Assume
that the residue characteristic is odd (`_h2 : (2 : 𝓀[F]) ≠ 0`), let
`hζ : (primitiveRoots 2 F).Nonempty` witness a primitive square root of unity
in \(F\), and let `η : Fˣ`. Then

```
(∃ s : Matrix.ProjGenLinGroup (Fin 2) 𝒪[F] →*
    PGL2ScalarGraph.Extension (hilbertNormResiduePairing hζ η),
  (PGL2ScalarGraph.projection (hilbertNormResiduePairing hζ η)).comp s =
    Matrix.ProjGenLinGroup.map (algebraMap 𝒪[F] F)) ↔
  Even (normalizedUnitOrder F (.ofMul η))
```

In words, the central extension
\[
1 \to \mu_2(F) \to \overline{G}_\eta =
  \big(\mathrm{GL}_2(F)\times\mu_2(F)\big)\big/\{(zI,(\eta,z)_2) : z\in F^\times\}
  \to \mathrm{PGL}_2(F) \to 1
\]
splits over \(\mathrm{PGL}_2(\mathcal O)\) exactly when the normalized order
of \(\eta\) is even, that is, exactly when
\(\eta \in \mathcal O^\times F^{\times 2}\).

## The objects in the statement

**The group \(\mathrm{PGL}_2(\mathcal O)\) and its map to
\(\mathrm{PGL}_2(F)\).** `Matrix.ProjGenLinGroup (Fin 2) 𝒪[F]` is Mathlib's
projective general linear group: the quotient of
\(\mathrm{GL}_2(\mathcal O)\) (`GL (Fin 2) 𝒪[F]`) by its centre. The centre
is the group of scalar matrices \(uI\) with \(u \in \mathcal O^\times\)
(Mathlib's `GeneralLinearGroup.center_eq_range_scalar`). The ring `𝒪[F]` is
the subring of elements of valuation at most one, and `𝓀[F]` is its residue
field. `Matrix.ProjGenLinGroup.map (algebraMap 𝒪[F] F)` is the homomorphism
\(\mathrm{PGL}_2(\mathcal O) \to \mathrm{PGL}_2(F)\) induced by applying the
inclusion \(\mathcal O \to F\) to the matrix entries. This map is injective:
if \(g \in \mathrm{GL}_2(\mathcal O)\) equals \(zI\) in \(\mathrm{GL}_2(F)\),
then \(z\) is an entry of \(g\) and \(z^{-1}\) an entry of \(g^{-1}\), so
\(z \in \mathcal O^\times\). Its image is the hyperspecial maximal compact
subgroup \(K = \mathrm{PGL}_2(\mathcal O)\) of Gan–Gao. The statement does
not use the injectivity.

**The quadratic Hilbert symbol.** `hilbertNormResiduePairing hζ`, from the
module `Langlands.KTheory.HilbertNormResiduePairing`, is the bimultiplicative
pairing \(F^\times \to \mathrm{Hom}(F^\times, \mu_2(F))\) with values in
`rootsOfUnity 2 F`. By `hilbertNormResiduePairing_apply`, its value at
\(\eta\) and \(z\) is `hilbertNormResidue hζ η z`. This is
\(\sigma(\beta)/\beta\), where \(\beta\) is a square root of \(z\) in the
splitting field of \(X^2 - z\) and \(\sigma\) is the arithmetic Artin
automorphism of \(\eta\) (Milnor's normalization, Remarks 15.9–15.10). The
characteristic of \(F\) is not two, because `hζ` gives an element of order
two in \(F^\times\). So `rootsOfUnity 2 F` is \(\mu_2(F) = \{1,-1\}\). By
`hilbertNormResidue_eq_one_iff_mem_normSubgroup`, the value is \(1\) exactly
when \(\eta\) is a norm from the splitting field of \(X^2 - z\), and it is
\(-1\) otherwise. This is the classical quadratic Hilbert symbol
\((\eta, z)_2\). Since inversion is trivial on \(\mu_2\), the value does not
depend on the choice between arithmetic and geometric normalization. With
odd residue characteristic, \(F\) has characteristic \(0\) or an odd prime,
so \(-1\) is a primitive square root of unity and a witness `hζ` always
exists. It is a proof of a proposition, so the statement does not depend on
which witness is used.

**The scalar graph extension and its projection.** For the character
\(c = \) `hilbertNormResiduePairing hζ η`, that is,
\(z \mapsto (\eta, z)_2\) on \(F^\times\), the module
`Langlands.Covering.BrylinskiDeligne.PGL2ScalarGraph` defines
`PGL2ScalarGraph.Extension c`. It is the quotient of
\(\mathrm{GL}_2(F) \times \mu_2(F)\) by the central subgroup `graph c`
\(= \{(zI, (\eta, z)_2) : z \in F^\times\}\). This is the group
\(\overline{G}_\eta\) of Gan–Gao. `PGL2ScalarGraph.projection c` sends the
class of \((g, a)\) to the class of \(g\) in `Matrix.ProjGenLinGroup (Fin 2) F`.
Its kernel is the image of the injective central map
`PGL2ScalarGraph.inclusion c`, \(a \mapsto [(I, a)]\) (`ker_projection`,
`inclusion_injective`, `inclusion_le_center`). `PGL2ScalarGraph.groupExtension c`
packages these maps as a Mathlib `GroupExtension` of
\(\mathrm{PGL}_2(F)\) by \(\mu_2(F)\).

**Splittings.** The left side of the equivalence asks for a group
homomorphism \(s : \mathrm{PGL}_2(\mathcal O) \to \overline{G}_\eta\) whose
composite with the projection is the map
\(\mathrm{PGL}_2(\mathcal O) \to \mathrm{PGL}_2(F)\) above. This means that
the restriction of the extension to \(K\) splits. The topology on \(F\)
enters only through the local-field structure (`[TopologicalSpace F]` and
`IsNonarchimedeanLocalField F`). The lift \(s\) is a homomorphism of the
underlying abstract groups (`→*`), and no continuity condition is imposed
on it.

**The normalized order.** `normalizedUnitOrder F : Additive Fˣ →+ ℤ`, from
the module `Langlands.ClassFieldTheory.Local.LocalFieldOrder`, is the
negative of the logarithm of the normalized discrete valuation
`discreteLocalValuation F`, which takes values in `ℤᵐ⁰`. It is a
homomorphism. The unit `localUniformizer F` has order \(1\)
(`normalizedUnitOrder_localUniformizer`). A unit has order \(0\) exactly when
its valuation is \(1\), that is, when it lies in \(\mathcal O^\times\)
(`normalizedUnitOrder_eq_zero_iff`). The argument `.ofMul η` is \(\eta\)
viewed in `Additive Fˣ`, and `Even` is evenness in `ℤ`.

## Even order and \(\mathcal O^\times F^{\times 2}\)

Write \(\varpi\) for `localUniformizer F` and \(v\) for the normalized
order. If \(v(\eta) = 2k\), then \(v(\eta\varpi^{-2k}) = 0\), so
\(\eta = u\,(\varpi^k)^2\) with \(u \in \mathcal O^\times\). Conversely, if
\(\eta = u x^2\) with \(u \in \mathcal O^\times\), then
\(v(\eta) = 2v(x)\). So \(v(\eta)\) is even if and only if
\(\eta \in \mathcal O^\times F^{\times 2}\), that is, if and only if the class
of \(\eta\) in \(F^\times/F^{\times 2}\) is represented by a unit of
\(\mathcal O\). Gan–Gao take \(\eta\) in \(F^\times/F^{\times 2}\), and their
condition "\(\eta \in \mathcal O_F^\times\)" has this meaning. If
\(v(\eta)\) is odd, then \(\eta \in \varpi\,\mathcal O^\times F^{\times 2}\).

## The role of the odd residue characteristic

Gan–Gao, §4 (printed p. 207), work in the tame case: \(F\) has residue
characteristic \(p\) and the degree \(n\) of the cover satisfies
\(p \nmid n\). Here \(n = 2\), so the condition is that \(p\) is odd. This is
the hypothesis `(2 : 𝓀[F]) ≠ 0`. With it, the quadratic Hilbert symbol is
tame. The proposition `HilbertNormResidueTameStatement` (module
`Langlands.KTheory.HilbertNormResidueTameStatement`, proved as
`hilbertNormResidue_tame` in `Langlands.KTheory.HilbertNormResidueTameProof`)
expresses the symbol through the tame symbol of the normalized valuation.
Two consequences explain the criterion.

- For \(u, z \in \mathcal O^\times\), \((u, z)_2 = 1\), because the tame
  symbol of two units is \(1\).
- For \(z \in \mathcal O^\times\), \((\varpi, z)_2\) is the quadratic
  character of \(\kappa^\times\) evaluated at the reduction of \(z\). This
  character is nontrivial, since \(\kappa^\times\) is cyclic of even order
  \(q - 1\).

So the character \(z \mapsto (\eta, z)_2\) is trivial on
\(\mathcal O^\times\) when \(v(\eta)\) is even, and nontrivial on
\(\mathcal O^\times\) when \(v(\eta)\) is odd.

The two directions of the criterion follow the source.

- Even order: if \((\eta, z)_2 = 1\) for all \(z \in \mathcal O^\times\),
  then \(g \mapsto [(g, 1)]\) on \(\mathrm{GL}_2(\mathcal O)\) is trivial on
  the centre \(\mathcal O^\times I\), because
  \([(zI, 1)] = [(I, (\eta, z)_2^{-1})]\). So it descends to a splitting over
  \(\mathrm{PGL}_2(\mathcal O)\). This is the sufficient condition of
  Gan–Gao, p. 211, for \(n = 2\).
- Odd order: a splitting gives \(\varphi(k) = [(k, \mu(k))]\) for
  \(k \in \mathrm{GL}_2(\mathcal O)\), with a homomorphism
  \(\mu : \mathrm{GL}_2(\mathcal O) \to \mu_2\). Since \(\varphi(zI) = 1\),
  \(\mu(zI) = (\eta, z)_2\) for \(z \in \mathcal O^\times\). But
  \(\mu(zI) = 1\). Gan–Gao, §4.6, deduce this from the factorization of
  \(\mu\) through the determinant. Directly,
  \(zI = \operatorname{diag}(z, z^{-1})\,\operatorname{diag}(1, z)^2\), and
  \(\operatorname{diag}(z, z^{-1})\) is the commutator of
  \(\operatorname{diag}(z, 1)\) with the matrix with rows \((0,1)\) and
  \((1,0)\). So \(\mu\) vanishes on it, and \(\mu\) also vanishes on squares,
  since its values have exponent two. This contradicts the nontriviality of
  \((\eta, \cdot)_2\) on \(\mathcal O^\times\).

The hypothesis is needed for the even direction. Take \(F = \mathbb Q_2\)
and \(\eta = -1\), of order \(0\). Here \((-1,-1)_2 = -1\), because
\(x^2 + y^2 = -1\) has no solution in \(\mathbb Q_2\), so \(-1\) is not a
norm from \(\mathbb Q_2(i)\). The argument of the odd case uses only that
\((\eta, \cdot)_2\) is nontrivial on \(\mathcal O^\times\), so it shows that
this cover does not split over \(\mathrm{PGL}_2(\mathbb Z_2)\).

## Scope

- The source works with a \(p\)-adic field (§4, p. 207). The statement
  covers every nonarchimedean local field of odd residue characteristic,
  including local fields of positive odd characteristic.
- The splitting is an arbitrary group homomorphism. Gan–Gao's nonsplitting
  argument in §4.6 also concerns abstract group homomorphisms.
- The field is quantified over an arbitrary universe `u`. The declarations
  `hilbertNormResiduePairing`, `normalizedUnitOrder` and
  `PGL2ScalarGraph.Extension` are universe-polymorphic and are used at this
  universe.

## Source

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018). The registered source is
`gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`. Printed
page \(p\) is one-based PDF page \(p + 18\) of the retained file.

- Introduction, printed p. 191 (PDF p. 209): the family
  \(\overline{G}_\eta = (\mathrm{GL}_2(F) \times \mu_2)/i_\eta(F^\times)\) with
  \(i_\eta(t) = (t, (\eta, t)_2)\), for \(\eta \in F^\times/F^{\times 2}\), is a
  central extension of \(\mathrm{PGL}_2(F)\) by \(\mu_2\). It "splits over
  the hyperspecial maximal compact subgroup \(\mathrm{PGL}_2(\mathcal O_F)\)
  if and only if \(\eta \in \mathcal O_F^\times\) (see §4.6)". The
  introduction does not repeat the residue-characteristic hypothesis of §4.
- §4, after Theorem 4.2, printed p. 211 (PDF p. 229): when \(p \nmid n\), the
  degree \(n\) cover is a pushout of the tame cover of degree
  \(\#\kappa^\times\), and "whenever \(\eta\) takes value in
  \(\mathcal O^\times \cdot F^{\times n}\), the cover \(\overline{K}\)
  splits". Here \(\overline{K}\) is the restriction of the cover to the
  base \(K\), so the condition gives a splitting over \(K\). These are
  stated as sufficient conditions only.
- §4.6, running example, printed pp. 211–212 (PDF pp. 229–230): for
  \(G = \mathrm{PGL}_2\), \(D = 0\) and \(n = 2\), the cover is
  \((\mathrm{GL}_2(F) \times \mu_2)/\{(z, (\eta, z)_2) : z \in F^\times\}\). It
  splits over \(K = \mathrm{PGL}_2(\mathcal O)\) when
  \(\eta \in \mathcal O^\times F^{\times 2}\) and does not split when \(\eta\)
  is a uniformizer. For a general \(\eta\) of odd order,
  \((\eta, z)_2 = (\varpi, z)_2\) for \(z \in \mathcal O^\times\), so the same
  argument applies.

The arithmetic Hilbert symbol follows John Milnor, *Introduction to
Algebraic K-Theory* (1971), §15, Remarks 15.9–15.10, printed pp. 151–152
(`milnor-1971-introduction-algebraic-k-theory`).

## Dependencies

- `Langlands.Covering.BrylinskiDeligne.PGL2ScalarGraph`:
  `PGL2ScalarGraph.Extension` and `PGL2ScalarGraph.projection`.
- `Langlands.KTheory.HilbertNormResiduePairing`: `hilbertNormResiduePairing`.
- `Langlands.ClassFieldTheory.Local.LocalFieldOrder`: `normalizedUnitOrder`.
- Mathlib: `Matrix.ProjGenLinGroup` and `Matrix.ProjGenLinGroup.map`, and the
  notations `𝒪[F]` and `𝓀[F]` (scoped in `ValuativeRel`).
