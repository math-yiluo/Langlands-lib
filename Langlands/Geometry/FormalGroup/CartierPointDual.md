# Primitive covectors on the Cartier dual from series points

Let $T$ be a finite commutative group scheme killed by a power of $p$ over a perfect
field $k$ of characteristic $p$, and write $A$ for its coordinate Hopf algebra.
`CartierSeries.dualCovector` takes a point $a:A\to C(p,k)$ whose constant term
is the counit to a primitive Witt covector on the Cartier dual $T^D$.
This is the group scheme form of `projectPoint` from `CartierPointProjection`.

## Construction

The affine point equivalence identifies convolution of maps with multiplication
of scheme points. Postcomposition with endomorphisms of $T$ gives an additive
map from the endomorphism group to the additive presentation of the point group.
Evaluating it on $p^n\operatorname{id}_T=0$ gives $a^{p^n}=1$. Together with
the constant term condition this gives the projectability required by
`projectPoint`, whose output lives over the convolution dual $A^*$.

The chosen coordinates of $T^D$ are related to $A^*$ by the spectrum
isomorphism for the affine group $T^D$. Full faithfulness of the Hopf spectrum
functor lifts that isomorphism to a Hopf map $A^*\to\mathcal O(T^D)$.
Lifting its inverse gives a left inverse, hence injectivity. Applying the
primitive covector functor to the Hopf map transports the projection to the
chosen coordinates.

## Laws

Convolution becomes addition and the identity maps to zero. Dilation acts by
Verschiebung. Scaling by a coherent sequence of $p$-power roots acts by the
Teichmüller lift of its initial term. Precomposition with coordinate Verschiebung
followed by raising every series coefficient to the $p$-th power acts by
Frobenius. These follow from the corresponding identities for `projectPoint`
and linearity and operator compatibility of the covector map.

For $f:T\to U$, pushing the point forward along $f$ gives pullback of its
covector along $f^D:U^D\to T^D$ (`dualCovector_comp`). Applying Hopf spectrum
reduces the naturality square for the coordinate maps to cancellation of the
spectrum isomorphism against its inverse. Composition of covector maps then
reduces the formula to `projectPoint_comp`.

Finally, `eq_one_of_dualCovector_eq_zero` assumes `HasTrivialPointNorms` over a
field extension of $k$. If the covector vanishes, injectivity of the coordinate
map implies vanishing before transport, so `CartierPointNorms` gives $a=1$.
