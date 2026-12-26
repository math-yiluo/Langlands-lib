# Rigidity for the line-twisted centralizer

Let $X$ be a smooth, proper, geometrically connected curve over $k$ and $D$
a line bundle. Use the pinned Kostant comparison `H : K.Centralizer q`
with good characteristic, reduced root datum on finite free lattices, and
compatible actions of the finite outer twisting group. Write $J$ for
`H.lineGroup D`, the commutative regular centralizer with both twists.
Fix a parameter $a$ over a field $\Omega$ over $k$ and a point
$x\in X(\Omega)$ where $a$ is regular semisimple.

For every scheme $R$ over $\Omega$, `lineMarked_injective` proves that
restriction of sections of $J_a$ on $X_R$ to $x_R$ is injective.
Consequently `lineRigidified_thin` gives at most one morphism between any
two $J_a$-torsors with trivializations at $x_R$, respecting those
trivializations. This assertion concerns the whole groupoid over each
$R$, including nonreduced tests.

* `lineChart_extends` uses the stabilizer evaluation and adapted frames
  of $D$ to extend the torus evaluation from the regular chart `lineChart`.
  The hypothesis on the frames suffices for this step.
* The mark shows the regular open is nonempty, so `AdaptedFrames.nonempty_of_curve`
  supplies the frames. The finite outer torsor supplies a finite étale
  surjective frame scheme. The twisted cameral map is finite flat surjective
  and étale on the regular open. Smoothness and geometric connectedness give
  integrality of the base changed curve. `TorusEvaluation.field_injective`
  now applies to the extended evaluation, using detection of functions on
  the split cameral cover by the fibre over the mark.
* `rigidified_thin_iff` identifies injectivity with uniqueness of arrows.
  `lineRigidified` uses `RigidifiedRepresentation.ofEvaluation` to assemble
  a rigidified presentation given a smooth commutative group scheme
  representing the classes and identifying contracted product with
  multiplication. Existence of such a representation remains a hypothesis.

This is a rigidity argument for the functor in Ngô, *Le lemme fondamental
pour les algèbres de Lie* (2010), §4.5.6 and Proposition 4.5.7, pp. 62–63,
using the cameral geometry of Lemma 4.5.1 and (4.5.4), pp. 60–62.
It needs neither a degree bound on $D$ nor the identification of the
whole group of sections with central invariants in Proposition 4.5.5.
