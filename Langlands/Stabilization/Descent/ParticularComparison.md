# The pinned fixed group at a triplet using the chosen coordinates

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.ComparisonStatement` is the forward comparison for a
number field triplet $X$. The hypotheses are simple connectedness of its
component group scheme, a rational splitting $d$, an actual pinned arrow
$b$ over the algebraic closure realizing the automorphism at the marked
rational point $a$, `X.a = 1` and `Uses X d`. Here $a$ is the change of
origin. `X.a` denotes the prescribed cocycle. The last hypothesis fixes
only the pair of matrix coordinates constructed by `Blocks.coordinates`.
It is an explicit choice when forming the triplet, since normalization of
an L-group alone does not determine the pinned twist.

The conclusion includes `Aligned d X.twist a b`, identifying the original
based twist, Galois action and contravariant dual. `Comparison X d` then
provides the following data for this very $X$.

* A normalized `Chart` with its faithful closed representation $R$ and
  continuous homomorphic Weil section matrices $\sigma$ transported to
  the size of `X.base.L`. The image of $R$ is its dual. A model on the
  Galois L-group embeds the pinned torus via $R$ and identifies the
  matrix roots with the coroots of $d$.
* Conjugation by $\sigma(w)$ implements the pinned Weil action, and by
  $t=$ `X.dualTwist` implements the dual point twist. The finite order
  matrix $t$ commutes with $\sigma(w)$. The extension of the twist to
  the pinned semidirect product fixes the Weil section.
* `Maximal X` on the given localizations, with twisted entry of left
  coefficient one and prescribed and actual cocycles represented by one.
  The heterogeneous equalities compare entries indexed by the two equal
  twisted L-groups. The section lies in the datum.
* `fixed X` is the image under $R$ of **all** fixed complex points, and
  is connected in the matrix topology. The ambient dual has trivial
  centre and the centralizer there of the fixed group is trivial.

The fixed group equality and connectedness together justify using the
whole fixed group as the neutral dual in the maximal datum. This statement
concerns construction at the specified coordinates. Selection of an
auxiliary occurrence and membership in an endoscopic family are separate.
