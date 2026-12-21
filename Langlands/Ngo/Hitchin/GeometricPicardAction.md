# The Picard action at a field point and changes of frame

For a parameter $a$ over $A$ and a test $T\to A$, the group on the test
curve $Y=X_T$ is $H=J_{a_T}$. `testPicardStack` is the stack of torsors
for this group, evaluated on schemes over $T$. Its fppf descent follows
from `bunStack_isStack` when $J$ is affine over the coefficient scheme.
This construction uses the full group $H$, including its components.

Take $T=\operatorname{Spec} k$. For an invariant characteristic map and
a compatible stabilizer evaluation as in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§4.3.1–2, p. 58, `geometricPicardAction` is the
bifunctor on the $k$-points of this stack and the groupoid `HiggsFiber`.
Both acting groups in the twisting construction are assumed affine.
`picardPointEquivalence` first identifies the stack point with an actual
$H$-torsor on $Y$. Then `picardAction` twists the Higgs pair. The action
comparisons for torsors are those of `PicardActionCoherence`.

Given a mark over $A$, `unframePoint` takes a framed torsor to the stack
point of its underlying torsor. Changing the frame leaves this functor
unchanged. `unframeTwistIso` applies the twisting bifunctor to the counit
of the point equivalence, identifying the result with the twist by the
underlying torsor. For smooth $J$ and algebraically closed $k$, every
stack point admits such a lift up to isomorphism, since the nonempty
torsor over the mark has a rational point.

The following two comparisons use a `RigidifiedRepresentation` as an
input. This is the smooth group representing the framed classes, with
thin framed groupoids and compatible multiplication. The motivating
case of §§4.5.6–7, pp. 62–63, has a regular semisimple mark.

* `RigidifiedRepresentation.arrowEquiv` works on every test. For framed
  objects $P,Q$, an arrow of underlying torsors determines the unique
  element of the marked group translating the image of the first frame
  to the second frame. Conversely equality of the translated classifying
  point with the second point gives a framed isomorphism. Thinness makes
  its underlying arrow unique. This retains stabilizers even if several
  changes of frame give the same classifying point.
* `RigidifiedRepresentation.stackComponents` assumes smooth $J$, a
  geometrically connected group at the mark, an algebraically closed
  field and a locally finite type smooth scheme atlas of the unframed
  stack. It composes `rigidifiedComponents` with `picardPointComponentsEquiv`.
  The component of each framed point maps to that of its underlying torsor.

These comparisons concern arrows, field points and components. They do
not prove representability, existence of an atlas or the relative stack
quotient assertion of Proposition 4.5.7.
