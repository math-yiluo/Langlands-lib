# The identity twist and the quasi-split ratio at infinity

`Arch.Weil.innerFormQuasiSplitCompatibility` proves
[`InnerFormQuasiSplitCompatibilityStatement`](ArchInnerFormStatements.md).
For the identity twist with cochain one, the inner-form value of two
strongly regular pairs equals the ratio of their quasi-split products.
The comparison allows separate choices for the two formulas. This is the
specialization described in Langlands and Shelstad, *On the definition of
transfer factors* (1987), §§3.4 and 3.7, pp. 25–26 and 28 of the PDF.

In the notation of [the factors](ArchFactors.md), let $l,r$ be the two
maps to the quotient torus $U$, and let $\chi$ be the character of
$H^1(F,U)$ obtained from the fixed dual element by
[archimedean sign duality](ArchDualityProof.md). The proof of `coordinate`
uses the trivial twisting cochain to turn each cochain $h\sigma(h)^{-1}$
into a locally constant torus cocycle. Pullback along $l$ identifies the
character on the first simply connected torus with the prescribed
restriction of $s_T$, and likewise for $r$. Naturality of sign evaluation
therefore gives $\Delta_{III_1}(i)=\chi(l_*[z_i])^{-1}$ on the first
side and $\Delta_{III_1}(j)=\chi(r_*[z_j])^{-1}$ on the second.

The relative cocycle has class $(l_*[z_i])^{-1}r_*[z_j]$. Evaluating
$\chi$ gives $\Delta_{III_1}(i)/\Delta_{III_1}(j)$. The resulting
individual witnesses complete the choices for the five-term formula.
The centralizer bounds give uniqueness of each $\Delta_{III_1}$ value,
and [choice independence](ArchIndependenceReduction.md) identifies the
products with the ones supplied for the quasi-split ratio. Expanding both
products and combining the factors proves the equality.
