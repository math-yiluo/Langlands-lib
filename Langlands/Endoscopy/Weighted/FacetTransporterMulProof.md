# Paired transporters compose

This module proves `PairedTransportersMulStatement` (module `Langlands.Endoscopy.Weighted.FacetTransporterMul`) as the theorem `Facet.pairedTransportersMul`. Let $g, g'$ be paired transporters from the charts $C, E$, and let $h, h'$ be paired transporters from the changed charts `C.rechart g` and `E.rechart g'`. Then $hg$ and $h'g'$ are paired transporters from $C$ and $E$. The proof does not use the prime and rank bound of the statement.

## Graded terms

The section `Graded` extends the multiplicativity of graded terms in `Langlands.Endoscopy.Weighted.TameGradingProduct` to `SameGradedTerm.pow`, `SameGradedTerm.zpow` and `SameGradedTerm.div`. If $x$ and $y$ have the same graded terms, so do $x^n$ and $y^n$ for every integer $n$. If moreover $x'$ and $y'$ have the same graded terms, so do $x/x'$ and $y/y'$. The integer case uses `SameGradedTerm.inv`, which needs no hypothesis that the elements are nonzero.

## Paired words

Three predicates in the namespace `Chart` describe the pieces of a coboundary in `Chart.PairedTransporters`.

- `TamePairedTori C E t t'` means that for every character $\chi$, the values of $\chi$ at the torus points $t$ of $C$ and $t'$ of $E$ lie in the tame fields and have the same graded terms.
- `TamePairedLifts C E a n n'` means that $n$ and $n'$ are rank-one lifts (`Chart.IsRootLift`) of the root $a$ in $C$ and in $E$. Their scalars lie in the tame fields and have the same graded terms.
- `PairedWords C E u u'` means that there are paired torus points $t, t'$, one list $l$ of roots, and lift functions $n, n'$ that are paired on every root of $l$, with
  $$u = \mathrm{point}_C(t)\prod_{a\in l} n(a), \qquad u' = \mathrm{point}_E(t')\prod_{a\in l} n'(a).$$

`Chart.PairedTransporters C E g g'` asserts that $g$ is fixed by the Galois group of the tame field, $g'$ is fixed likewise, and for each tame operator realized by $\sigma$ and $\sigma'$ the coboundaries $g^{-1}\sigma(g)$ and $g'^{-1}\sigma'(g')$ satisfy `PairedWords`.

## Rearranging words

The torus points of a chart are multiplicative (`point_mul`). Paired torus points multiply (`TamePairedTori.mul`), because character values are multiplicative (`CocharacterDatum.characterValue_mul`) and so are graded terms.

Two facts on rank-one lifts, proved in the modules `FacetRootLiftProof` and `FacetRootLiftScaling`, allow us to move torus points through words.

- `TamePairedLifts.reflect` shows that a paired lift $(m, m')$ of the root $a$ moves a paired torus point past itself, $m\,\mathrm{point}(s) = \mathrm{point}(s_1)\,m$. The new torus point is paired, since its character values are those of $s$ at the reflected characters (`Facet.rootLiftReflection`).
- `TamePairedLifts.scale` shows that two paired lifts of one root differ by a paired torus point, $m = \mathrm{point}(r)\,n$. The character values of $r$ are $(d/c)^{\langle\chi,a^\vee\rangle}$, where $c$ and $d$ are the two scalars (`Facet.rootLiftScaling`). They are paired by `SameGradedTerm.zpow` and `SameGradedTerm.div`. The value of an integer power in the tame field is computed by `tame_coe_zpow`.

`TamePairedLifts.cons` prepends a paired lift $(m, m')$ of $a$ to a paired word $\mathrm{point}(s)\prod_{l} n$. First $m$ is moved past $\mathrm{point}(s)$ by `reflect`. There are then two cases.

- If $a$ occurs in $l$, then $m = \mathrm{point}(r)\,n(a)$ by `scale`. The new word has the list $a :: l$, the same lift functions, and the torus point $s_1 r$.
- If $a$ does not occur in $l$, the lift functions are changed at $a$ only, to $m$ and $m'$. The product over $l$ is unchanged.

By induction on the list, `PairedWords.list_mul` shows that a word of paired lifts followed by a paired word is a paired word. `PairedWords.mul` then shows that paired words multiply.

## Changing the chart back

`Chart.rechart` keeps the pinning, the Levi coordinates and the root vectors, and replaces the chart element `C.g` by $g\,C.g$. So a rank-one lift $n$ of `C.rechart g` gives the rank-one lift $g^{-1}ng$ of $C$ with the same scalar (`IsRootLift.of_rechart`). The torus points of `C.rechart g` are the $g$-conjugates of those of $C$ (`Chart.rechart_point`).

Conjugating a product by $g^{-1}$ conjugates each factor (`conj_list_prod`). Thus `PairedWords.of_rechart` shows that if $(u, u')$ is a paired word of the changed charts, then $g^{-1}ug$ and $g'^{-1}u'g'$ form a paired word of $C$ and $E$, with the same torus points and list.

## The coboundary of a composite

Galois fixedness of $hg$ and $h'g'$ follows from that of the factors, since the Galois action on points is multiplicative (`smul_mul'`). For a tame operator realized by $\sigma$ and $\sigma'$,
$$(hg)^{-1}\sigma(hg) = g^{-1}\bigl(h^{-1}\sigma(h)\bigr)g \cdot g^{-1}\sigma(g),$$
and likewise on the side of $E$. The first factors form a paired word by `PairedWords.of_rechart` applied to the hypothesis on $h, h'$. The second factors form a paired word by the hypothesis on $g, g'$. `PairedWords.mul` concludes.
