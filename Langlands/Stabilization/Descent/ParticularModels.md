# Dual models before selecting a global triplet

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.ModelsStatement` supplies the dual inputs needed to use
this representative in `Endoscopy.Global.Setting` and
`GeometricCoefficients.Triplet`. It is an internal consequence sought from
the induced representation construction in `Elliptic.DualModelConstruction`
and transport of dual models in `Endoscopy.Global.DualExtension`.

Fix a number field, a global K-group $H$, one of its components, a global
quasi-split twist of $H$, Galois pinning data $d$ for that component and
an automorphism $\theta$ of the component. For **each** `Blocks d θ`, let
$(L,t)$ be `B.coordinates`. The proposition has three conclusions.

* For every continuous Weil projection the constant function one is a
  cocycle on the pullback of $L$, and both $t$ and $t^{-1}$ normalize the
  pullback by conjugation on its matrix coordinate.
* `Models` gives a dual model for the quasi-split group with Galois L-group
  $L$ and a dual model for each local quasi-split group with the pullback
  of $L$ by the specified restriction map of algebraic closures.
* The pinning torus is maximal over the number field. Using this torus and
  the derived cover of the selected component gives `choice`. For the
  component itself there is a dual model with this torus embedded by
  `dualSection` followed by the induced representation. Its matrix roots
  at this embedding are exactly the geometric coroots of $d$.

All entries use the same block coordinates. This supplies dual models and
normalizing equations independently of the adelic spectrum, the choice of
levels and the selection of a global family.
