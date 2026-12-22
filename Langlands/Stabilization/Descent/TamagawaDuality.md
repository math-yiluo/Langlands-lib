# Passing to characters in the adelic index

`Langlands.Stabilization.Descent.TamagawaDualityStatement` formalizes
the passage to (2) in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.7.14, pp. 910–911.

For a `TwistedElliptic.TorusResolution` with maps
\(T_{\rm sc}\xrightarrow{r} T\xrightarrow{v} V\), `XStar` uses the
characters after base change to the algebraic closure, written
multiplicatively. The action is `characterLattice.galoisRepresentation`.
The maps on characters use composition with the base change of the
original morphism of group schemes. The map `dualRestriction` is
\[
 [X^*(V)\xrightarrow{v^*} X^*(T)]
 \xrightarrow{(1,r^*)}
 [X^*(V)\xrightarrow{r^*v^*} X^*(T_{\rm sc})].
\]
The pairs sit in degrees \(-1,0\), so total degree zero computes
\(H^{1,0}\) in (2). The adjoint adelic map is `toTorus` of
`TamagawaTriangle`.

The duality input is the degree-two case of Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, Lemma C.2.A, p. 148, with
compatibility for the indicated maps. The lemma pairs adelic classes
with character cohomology into \(\mathbb Q/\mathbb Z\). Composing with
\(t\mapsto\exp(2\pi i t)\) gives complex characters. For the covering
pair, finiteness of the character cohomology is assumed, so every
complex character takes values in roots of unity and the pairing is
given as an isomorphism `a`. For the other pair only injectivity of
the map `b` from adelic cohomology is needed.

With these inputs and the vanishing and continuity hypotheses of the
adelic triangle, the statement identifies `R.DegreeOneCokernel` with
the character group of the cokernel of (2). It specifies the value on
each pair of representatives and equates `R.d` with the index of the
image of (2). The statement does not construct the duality pairings.
