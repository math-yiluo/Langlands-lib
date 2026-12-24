# The stable geometric expansion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.9 (p. 704), define the geometric side for a quasi-split
inner triplet by the formula
\[
 S_{\mathrm{géom}}^{\tilde G}(f)
 =\sum_{\tilde M\in\mathcal L(\tilde M_0)}
 \frac{|W^M|}{|W^G|}
 \sum_{\mathcal O\in\tilde M_{\mathrm{ss}}(F_V)/\mathrm{st\mbox{-}conj}}
 S_{\tilde M}^{\tilde G}(SA^{\tilde M}(\mathcal O,V),f).
\]

`System.Expansion` fixes a maximal split torus and a finite enumeration
of Levi spaces containing it on the group side. Exhaustivity and
distinctness are expressed by equality of the images of the Levi groups
as subgroup functors. The corresponding quasi-split inner entries of the
coefficient system come with group isomorphisms intertwining the twists
at the chosen origins. `ratio` uses the orders of the relative Weyl
groups of the same torus in the Levi and the ambient group.

Fix \(V\), auxiliary coordinates and Haar measures as in the coefficient
system. `stable` supplies the stability of each Levi coefficient.
`Input.descend` factors such a distribution through the stable test
quotient. Applying the supplied linear map `weighted` for the stable
weighted orbital pairing gives `term`. The realization of these maps
as the geometric pairings and the stability hypotheses are separate
inputs.

`Sgeom` evaluates the formula on one stable test at a time. Its inner
sum is `finsum`, which agrees with the finite sum on functions of
finite support and returns zero on functions of infinite support.
Pointwise finiteness and linearity therefore require a separate proof.
