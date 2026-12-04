# Displacement of two finite-action fixed points

`ThetaFixedDisplacementStatement` has the following setting. Let \(F\) be
a nonarchimedean local field and \(K = F^{\mathrm{ur}}\) its maximal
unramified extension. Let \(H\) be an affine group over \(K\) with
building data \(B\). A finite group \(\Theta\) **of order prime to the
residue characteristic of \(F\)** acts on \(H\) by \(\theta\), and on the
reduced building of \(B\) by compatible chart isomorphisms. Let
\(c : C \to H\) represent the fixed functor, and let \(j : G \to C\) be an
open immersion with \(G\) connected reductive. Let \(S\) be the maximal
split torus of the supplied building data \(B_0\) of \(G\). Consider a
translated chart of \(B\), by \(g \in H(K)\), whose ambient maximal split
torus carries \(S\) via \(f\). The displacement between any two
\(\Theta\)-fixed points of this chart then lies in the image of the real
cocharacters of \(S\) under \(f\), followed by the quotient by the
annihilator of the ambient relative roots.

The order hypothesis is necessary. For \(K = \mathbb{Q}_2^{\mathrm{ur}}\),
let the involution of \(\mathrm{SL}_2\) given by conjugation by
\(\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\) act on \(\mathrm{SL}_2\).
Its fixed group is an anisotropic norm-one torus, yet it fixes two
distinct vertices of one apartment. The proof uses the hypothesis only
in the split-rank bound `fixedResidueSplitRank`. There it shows that the
order of \(\Theta\) is a unit in the valuation ring of \(K\).

The full integral model of the pair has a neutral component preserved by
the action and a reductive residue quotient. Its split integral tori
include those corresponding to the apartment torus and to \(S\).
The specialization of \(S\) in the reductive quotient is fixed and
remains maximal split in the fixed group, by the bound on fixed split
ranks. Every root of the reductive quotient vanishes on the displacement
by integral opposite factorization. Accordingly a real cocharacter
representing that displacement specializes to a real direction of the
split component of the quotient.

To compute the action on the split component, compensate each acting
element by an integral conjugation carrying the integral apartment torus
back to itself. This conjugation fixes the two building points and acts
trivially on the center of the residue quotient. Transport of cocharacter
directions through the chart shows that the induced action on the
specialized central direction preserves its image in the reduced
translation space. Averaging the central cocharacters factors this
image through the split torus in the fixed group. Natural specialization
then gives the required real cocharacter of \(S\).

This is a pairwise displacement proof of the fixed-direction bound in
corrected Proposition 12.4.1 of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), corrections of 1 November 2024, PDF p. 47. The use of a
neutral integral model and its residue quotient follows §§12.2.3–12.2.5
and Prasad–Yu, *On finite group actions on reductive groups and buildings*,
§§1.1–1.6. Kaletha–Prasad §12.2.2, printed p. 439, makes the same
assumption that the residue characteristic does not divide the order of
\(\Theta\).
