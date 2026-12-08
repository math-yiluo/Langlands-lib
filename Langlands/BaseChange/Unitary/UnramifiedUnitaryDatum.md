# Unramified unitary data over local fields

`UnramifiedUnitaryDatum n` gives matrix coordinates for a finite product of
local unitary and exchanged factors of matrix size \(n\). The finite index
type \(W\) has an involution \(w\mapsto\bar w\). Each \(B_w\) is a
characteristic-zero nonarchimedean local field, with its valuation and
topology supplied by `LocalFieldData`. The ring isomorphisms
\(c_w:B_{\bar w}\simeq B_w\) are continuous in both directions and compose
to the identity on paired indices. At a fixed index `fixedConj` is the
resulting automorphism of \(B_w\).

The datum and the accompanying regular unit proposition form item U2 of
the unitary stable base change design in
`notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md`.

`IsUnramifiedQuadratic` uses the equalizer subfield \(F_w=B_w^{c_w}\).
It requires \([B_w:F_w]=2\) and a uniformizer of \(B_w\) in \(F_w\).
In the normalized additive valuation, the latter says that the value
group of \(F_w^\times\) contains \(1\), so the ramification index is one.
The fixed subfield is closed by continuity of \(c_w\), and its residue
field is finite, so the residue extension is separable. See Serre,
*Local Fields*, Ch. II, §2, Proposition 3 and Corollary 1, pp. 28–29.

## Groups, levels, and norm

The form units \(J_w\in\mathrm{GL}_n(\mathcal O_{B_w})\) satisfy
\(c_w({}^{t}J_{\bar w})=J_w\). On `D.R`, the product of the matrix
algebras, `D.conjugateTranspose` applies transposition and the field
isomorphisms with their index exchange. `D.involution` is the
\(\mathbf Q\)-linear algebra involution
\[
  \theta(X)_w=J_w\,c_w({}^{t}X_{\bar w})\,J_w^{-1}.
\]
The Hermitian condition and \(c_w c_{\bar w}=1\) give the involution law.
The topology is the product of the entry topologies. The subring `D.order`
requires integral entries and is an open, compact set because all indexing
types are finite.

`D.H` is the group of units of `D.R`. The unit map of the involution,
composed with inversion, is `D.twist`, a continuous involutive group
automorphism. Its closed fixed subgroup `D.G` is the unitary group.
`D.KH` is the compact open subgroup of order units, imposing integrality
on the unit and its inverse. Each \(c_w\) preserves the valuation ring
and both \(J_w\) and \(J_w^{-1}\) are integral. Hence the twist preserves
`D.KH`. The level `D.KG` is its compact open preimage in `D.G`.

At a fixed index the unitary equation is
\(c_w({}^{t}g_w)J_w^{-1}g_w=J_w^{-1}\). The inverse form defines a
self-dual integral Hermitian lattice. Its unitary group over the
valuation ring descends from the split general linear model along the
unramified quadratic extension of valuation rings. Thus the levels are
the stabilizers from the hyperspecial model in Kottwitz's setup.
The corresponding unit elements are the two level indicators with Haar
volume one. [Kottwitz, *Base change for unit elements of Hecke algebras*, pp. 237–240](https://www.numdam.org/item/CM_1986__60_2_237_0/)

`D.norm` is the quadratic twisted norm
\(N(\delta)=\delta\,\vartheta(\delta)\), where \(\vartheta\) is `D.twist`.
`norm_twistedConj` is its equivariance law
\(N(h^{-1}\delta\vartheta(h))=h^{-1}N(\delta)h\).
The twist, fixed subgroup and norm use the `AlgebraInvolution` and
`UnitaryTwistedNorm` operations directly. `D.normCentralizer` is the
ordinary centralizer algebra of \(N(\delta)\).
`D.involution.normCentralizerInvolution δ` restricts the map
\(X\mapsto\delta\theta(X)\delta^{-1}\) to this centralizer algebra.
Its square on \(R\) is conjugation by \(N(\delta)\), which acts
trivially on the centralizer algebra. Composing with inversion on
units gives \(\operatorname{Int}(\delta)\circ\vartheta\), the
fixed-point automorphism for the twisted centralizer.
`D.twistedCentralizerUnitaryEquiv` identifies that centralizer with
the unitary group for this involution.
[Kottwitz, *Base change for unit elements of Hecke algebras*, p. 238](https://www.numdam.org/item/CM_1986__60_2_237_0/)

## Regular centralizers and products

`D.IsRegularSemisimple` requires each component characteristic polynomial
to be separable. Such a component is cyclic. Every commuting matrix is
a polynomial in it, which gives `commute_of_commute_regular`
componentwise.

`D.centralizerConj` and `D.twistedCentralizerConj` are continuous group
isomorphisms induced by ambient conjugation. Write
\(b=h\gamma h^{-1}\) and take \(d=1\) if \(b\in G\), or \(d=\delta\)
if \(b=N(\delta)\). In both cases \(d\vartheta(b)d^{-1}=b\), so
\(h^{-1}d\vartheta(h)\) centralizes \(\gamma\). For any \(z\) commuting
with \(\gamma\), the same is true of \(\vartheta(z)\). Commutativity
then gives
\[
  d\vartheta(hzh^{-1})d^{-1}=h\vartheta(z)h^{-1}.
\]
This proves that conjugation carries the unitary centralizer of
\(\gamma\) onto the ordinary or twisted centralizer in question.
The inverse is conjugation by \(h^{-1}\), and both maps are continuous
for the subgroup topologies.

`D.prod E` forms the product at a common matrix size by disjoint union of
index families. `prodHEquiv` identifies the linear group with the product
of the linear groups and intertwines the component twists.
`prodGEquiv` identifies the fixed group with the product of the fixed
groups, with the respective product topologies.
