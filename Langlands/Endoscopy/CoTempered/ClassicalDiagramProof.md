# Commutativity of the classical diagram on the marked induction

`Langlands.Endoscopy.CoTempered.MainDiagram.classicalDiagram` proves
`ClassicalDiagramStatement`, the conditional form of [AGIKMS,
Theorem 6.5.1](https://arxiv.org/abs/2410.13504v3), pp. 114–118.
It takes the classical models, packet and analytic hypotheses of
`ClassicalDiagram` and the image and top action of Lemma 6.4.3 as inputs.

Write $S,V,P$ for `M.top`, `M.vertical`, `M.paired`, and $j$ for `M.into`.
The identity on the full sorted induction is
\[
  P V = c\, V S, \qquad
  c=\left.\frac{\gamma_A(s,{}^c\psi_{\rm GL}\otimes\psi_0,\psi_E)}
                   {\gamma_A(s,{}^c\psi_{\rm GL}\otimes\phi_{\pi_0},\psi_E)}
     \right|_{s=0}.
\]
The superscript on the block denotes field conjugation. Evaluation at zero
means the value of the analytic extension of the quotient from a punctured
neighborhood. This value is nonzero, so the arrow in the commuting square
is $c^{-1}P$.

## Identifying the maps

First `pairedExtension` gives the two extension formulas of Lemma 6.3.1
for the one-block presentation. `K.ambient` identifies the ambient group,
and `StarAt.inducing` transfers the nonzero weight to the support class of
`K.inducingOcc`. Applying `pairedDescent` to the reflection identity and
the product and reordering models yields the two naturality squares for
`e`, injectivity of the maximal map at zero, and the expression of
`e.paired` in product coordinates. Both $zP$ and `e.paired` composed with
$z$ have the same expression after `C.source`. Its injectivity therefore
gives $zP=\mathtt{e.paired}\,z$.

## Comparison and specialization

On a punctured neighborhood, `upperRectangle` gives equality of the two
paths through the long maps. `rawContinuation` identifies the two raw
integrals on the included image, using the two pushforwards of the given
Haar measure. `traceGamma` factors the multipliers into a common nonzero
factor times the respective mixed factors, and identifies the quotient in
Arthur-over-Langlands order with `X.factors.ratio`.

For the two nonvanishing tests, `exists_detecting_section` chooses a
nonzero vector in the marked ambient occurrence using irreducibility.
Its image under `X.incl` is nonzero. By the range equality in
`M.Specialization` this image is $Vjf$ for some $f$. On $jf$ the top
operator acts by $\lambda$, equal to $1$ in even length and to the
residual character value in odd length. A character value is a unit.
Thus both $Vjf$ and $VSjf=\lambda Vjf$ are nonzero. The coordinate
identities for the sorted and vertical maps and injectivity of $z$
transport these tests to the zero fiber.

Now `specialization` applies with the regularity of the three composites,
maximal injectivity and naturality. Before identifying translates, it gives
$V'S_0=c^{-1}M_0V_0$, where $S_0,M_0$ are the sorted and maximal arrows
at zero and $V_0,V'$ are the two verticals. It also gives `Charts.OnImage`.
On sections constant in the maximal chart, the dotted arrow after inclusion
has extended coefficients equal to those of $c^{-1}i'M_0$, with $i'$ the
right inclusion. No regularity on the whole opposite induction is used.

`ExtendsAtZero.unique` identifies the scalar in the paired commutation
statement with this same $c$. Transporting the equality by the supplied
coordinates $s,z$ and cancelling $z$ gives $PV=c\,VS$ for every section.
Restricting to $jf$ gives $PVjf=c\lambda Vjf$. In even length the assumed
surjectivity of $j$ makes $S$ the identity everywhere, so $PV=cV$ on the
entire sorted induction. The separate scalar equation of Corollary 6.5.2
is outside this implication.
