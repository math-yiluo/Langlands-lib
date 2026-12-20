# Toral charts from conjugation

`conjugateToralChart` proves `ConjugateToralChartStatement`. It combines the
normalizer calculation used for independence of the star action with descent
of characters evaluated over the dual numbers.

Write $c$ for the given isomorphism from the base change of the embedded
torus to the pinned torus. For a Galois element $\sigma$, descend the
inverse conjugation by $\sigma$ and compose with the given conjugation.
The resulting point normalizes the pinned torus. The normalizer theorem
supplies a Weyl element $w$ whose weight map is pullback by the inverse of
this composite torus automorphism. The composition formula for descent
then gives

$$
  \sigma(c^*\chi)=c^*\bigl(w(\sigma\chi)\bigr).
$$

The first condition of `PinnedChart` carries each reflection on the pinned
side to a reflection in the specified Levi. Induction on subgroup closure
extends this to the weight map of $w$. The second condition identifies the
remaining Galois action with the prescribed pinned action, giving the first
clause of `ToralChart`.

For the second clause, transport the given pinned tangent vector back by
$c^{-1}$. Postcomposition on the Lie kernel is functorial. Cancelling the
inner automorphism shows that the image of this transported vector under
the embedded torus inclusion is the field extension of the rational vector
$x$. Under `Lie.kernelBaseChangeEquiv`, this image is fixed by every
coefficient automorphism over the base field. The inclusion induces an
injection on Lie kernels because the underlying scheme map is a
monomorphism, so the vector on the torus is fixed as well.

Apply `GaloisPointComparison.characterValue_galoisRepresentation_untwist`
with the coefficient map of $\sigma^{-1}$ on dual numbers. Fixedness gives
the required equality of test points. Taking the infinitesimal coefficient
and cancelling $\sigma^{-1}$ gives the Galois law for character values.
Evaluation of a pulled-back character on the transported vector equals its
original evaluation by functoriality and $c\circ c^{-1}=1$. Substitution
now gives the law for the specified toral point.
