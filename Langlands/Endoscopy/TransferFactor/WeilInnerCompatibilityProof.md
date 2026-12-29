# Relative transfer factors for the identity twist

`Langlands.Endoscopy.TransferFactor.Weil.innerFormQuasiSplitCompatibility`
proves `Weil.InnerFormQuasiSplitCompatibilityStatement` from
[WeilInnerFormStatements](WeilInnerFormStatements.md). Fix the data of
`Weil.IsQuasiSplitTransferData` over a nonarchimedean local field $F$. Take
$G'=G$, $\psi=\mathrm{id}$ and $u(\sigma)=1$. If both points of $G(F)$
are strongly regular, every value of `IsInnerFormRelativeFactorValue` equals
every value of `IsRelativeFactorValue` for the same two pairs. The hypotheses
supply admissible choices for both evaluations, which can differ.

The formulas are those of R. P. Langlands and D. Shelstad, *On the definition
of transfer factors*, Math. Ann. 278 (1987), §3.4, pp. 25–26, and §3.7,
pp. 28–29 of the retained copy (`langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## The two coordinates of the relative invariant

Take the cocycle $z$ and the fixed dual point $\kappa$ witnessing the value
selected by `deltaIIIOneRel`. Pairing with $\kappa$ gives a character
$\chi$ of $H^1(F,U)$ by `exists_hom_hasTorusValue_iff`. Let $i,j$ be the maps
to $U$ from the two tori $T_{\mathrm{sc}}$ and $\bar T_{\mathrm{sc}}$ in the
simply connected cover.

The private lemma `coordinate` treats each torus separately. For $u=1$ the
first coordinate $x_\sigma$ maps to $h\sigma(h)^{-1}$ in the simply connected
cover. The inclusion of the torus is injective and Galois equivariant, so the
cocycle identity follows from the identity in the cover. Local constancy follows
from that of the Galois orbit of $h$. Thus $x$ represents the ordinary
invariant for the given group point. The restriction equation in `IsSUElement`
identifies the pullback of $\kappa$ along $i$ with the restriction of $s_T$.
Naturality of the Tate–Nakayama pairing (`hasTorusValue_torusH1Map`) gives
$\chi(i_*[x])^{-1}$ as an ordinary $\Delta_{\mathrm{III}_1}$ value. The
second coordinate $x'$ gives $\chi(j_*[x'])^{-1}$ by the same argument.

The defining equation of $z$ gives $[z]=(i_*[x])^{-1}j_*[x']$ by pointwise
equality of representatives. Consequently the relative term is
$$
\chi([z]) = \chi(i_*[x])^{-1}\chi(j_*[x'])
          = \frac{\chi(i_*[x])^{-1}}{\chi(j_*[x'])^{-1}}.
$$

## From the two coordinates to the quotient

The inner-form witnesses include choices admissible at the images in $G(F)$
of the two torus points. Only the `deltaIIIOne` field of `IsQuasiSplitChoice`
depends on the group point. Replacing it by the witnesses just constructed
makes those same choices admissible at the two original group points.
Strong regularity gives the centralizer conditions by `Weil.choiceCentralizerLeTorus`.

Apply [Weil.deltaZeroIndependence](WeilRelativeIndependence.md) to the numerator
and denominator separately to use these choices in the quasi-split quotient.
`deltaIIIOneValueEq` then identifies the ordinary terms in `deltaZero` with the
two inverse character values. The displayed formula and rearrangement of the
remaining four factors in $\mathbb C$ give the desired equality. This step uses
no cancellation of discriminant factors.
