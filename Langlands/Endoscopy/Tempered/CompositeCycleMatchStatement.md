# The composite block in the cycle extension

`Langlands.Endoscopy.Tempered.CompositeCycleMatchStatement` connects a composite
twisted endoscopic datum $G_+\times G_-$ of a general linear block to
`Langlands.Endoscopy.Tempered.CycleExtensionStatement`. The
notation `CompositeData`, `Matches`, `value`, `extendedTheta`, `Identity` and
`CompositeMatch` is that of `Langlands.Endoscopy.Tempered.CompositeBlockStatement`.

## The product identity

`CompositeData.ProductIdentity Q` is the local output of the global comparison
for the composite datum. It asserts that there are finitely many pairs
`P j : Real.LocalFormPair` (`Langlands.Endoscopy.Real.LocalFormProduct`), each a
space of tests with a twisted and a stable linear form, such that:

* at every `j` the twisted and stable forms agree;
* at every `j` some test has nonzero stable value (`HasNonzeroTest`);
* for every `f` matching a finite sum of tensors `hp`, `hm` and every choice of
  tests `x j`,
  $$\mathrm{extendedTheta}(f)\prod_j \mathrm{twisted}_j(x_j)
    =\mathrm{value}(hp,hm)\prod_j \mathrm{stable}_j(x_j).$$

This is the shape of Arthur's argument for Lemma 6.6.3 (pp. 357–358). Embed the
local field as the completion $\dot F_u$ of a global field, and the local discrete
parameter as the component at $u$ of a global parameter $\dot\phi$. The global
Lemma 5.4.2 then gives a product over a finite set of places $V$ of local twisted
and stable linear forms. At each $v\neq u$ in $V$ the local analogue is available: at an
archimedean place Arthur takes it from the theory of twisted endoscopy for real
groups (Mezo), and at a nonarchimedean place it follows by induction or from
Lemma 6.4.1. Outside $V$ the data are unramified, and those places are not
recorded here. The pairs `P j` are the places $v\ne u$ of $V$.
Mok follows the same pattern for unitary groups (§7.3, p. 197). The definition
records only this local output. It makes no assertion about global fields,
automorphic representations or the trace formula.

## The statement

Assume `CompositeBlockStatement` and `CycleExtensionStatement`. Let `Q` be
composite data with `Q.ProductIdentity`. Suppose every Schwartz–Bruhat function on the
GL chart matches some finite sum of tensors, which is the existence of the transfer to
$G_+\times G_-$. Take the chart, measure, representation, standard module,
Whittaker data with the binders of `CompositeBlockStatement`, and the cycle
automorphism `η` of `CycleExtensionStatement`, which rotates the $m+1$ factors and
applies `glTwist` to the last. Then:

1. `Q.Identity` holds. This is the specialization of the product identity. Pick at
   each `j` a test with nonzero stable value. The twisted value there is the same
   and nonzero, so the product of the other factors cancels.
2. There is an extension `A : Extension (glTwist σ n hσ) π` with
   $A\circ q=q\circ T_{\mathrm{op}}$ that preserves every Whittaker functional of
   $\pi$ for `U` and `χ`.
3. `CompositeMatch Q α` is total, and every `CompositeMatch Q α f z` gives
   `twistedDistribution μ π ha A f = z`. These are the two single-factor hypotheses
   on `Match` in `CycleExtensionStatement`.
4. On the external tensor product of $m+1$ copies of $\pi$ there is an extension
   `A'` for `η`, given on pure tensors by rotation followed by $A$ in the last slot,
   on which `CycleMatch μ m (CompositeMatch Q α)` is total and exact.

Item 2 and the exactness in item 3 come from `CompositeBlockStatement` applied to
item 1. Totality takes, for a given test, one transfer of its pullback, as a single
term. Item 4 is `CycleExtensionStatement` with `Match := CompositeMatch Q α`.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations*, §6.6,
  Lemma 6.6.3 and its proof, pp. 357–358; Lemma 5.4.2, p. 286.
* C. P. Mok, arXiv:1206.0882v5, §7.3, p. 197.
* AGIKMS, arXiv:2410.13504v3, Appendix D.2, p. 181 (signed cycles of GL blocks in
  the tempered Levi calculation), and Appendix E.3 (the product argument for real
  composite data, whose local forms `Langlands.Endoscopy.Real.LocalFormPair`
  formalizes).
