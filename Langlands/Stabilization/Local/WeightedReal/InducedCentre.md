# Central Weil classes and an induced real torus

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, pp. 493–494, formulas (3) and (5), the passage to
auxiliary groups uses a central extension
\[
1\longrightarrow C_\natural\longrightarrow G_\natural
  \longrightarrow G\longrightarrow 1
\]
by an induced real torus. The dual centres occur in the exact sequence
\[
1\longrightarrow Z(\widehat G)\longrightarrow Z(\widehat G_\natural)
  \longrightarrow \widehat C_\natural\longrightarrow 1. \tag{3}
\]
In descending an endoscopic datum, a cocycle valued in the first centre
is known to be a coboundary in the second. Formula (5) says that
\[
H^1(W_{\mathbb R},Z(\widehat G))\longrightarrow
H^1(W_{\mathbb R},Z(\widehat G_\natural))
\quad\text{is injective}. \tag{5}
\]

`InducedCentreStatement` uses `Z` for \(C_\natural\), `H` for
\(G_\natural\), and the full fppf quotient by the central closed
subgroup. The group schemes `H` and `G` are connected reductive.
The centre of the complex dual is realized as the complex characters of
the algebraic fundamental group, with Galois action by precomposition
with the inverse and the topology of pointwise convergence. The maps in
(3) are pullbacks along the maps of fundamental groups.

The statement includes the fixed-point surjectivity used on p. 494 and
expresses (5) on representatives. Both assertions are given for any
group \(W\) with a topology and a continuous homomorphism \(\rho\) to
the absolute Galois group of \(\mathbb R\). Thus one can take the real
Weil group with its projection. Every \(\rho(W)\)-fixed character of
\(\pi_1(Z)\) lifts to a \(\rho(W)\)-fixed character of \(\pi_1(H)\).
For two continuous central cocycles \(a,b\) on \(W\), their pullbacks
are cohomologous exactly when \(a,b\) are. The convention in
`Endoscopy.MW.SameParameter` is
\(b(w)=z\,a(w)\,\rho(w)(z^{-1})\) for a single \(z\) in the centre.
Taking \(a=1\) gives the coboundary test used in the descent.
