# Proof of the pinned twist comparison

`pinnedTwist_spec` proves `PinnedTwistStatement`.

## Projection and the inner correction

The exact sequence in `pinnedAutomorphismGroup` splits by the pinned lift.
Over an algebraically closed field its kernel consists exactly of inner
automorphisms by points of the original group. In one direction the action of
an adjoint point is fppf locally inner, so
`IsFppfLocallyInner.exists_innerIso_of_isAlgClosed` applies. In the other,
pass the conjugating point to the adjoint quotient. Thus a prescribed pinned
lift $L$ and an automorphism $e$ project to the same element precisely when
$Le^{-1}$ is conjugation by a point. This gives the required correction and
the uniqueness of the based action. Conjugation commutes with extension of
scalars in `baseChange_innerIso_hom`, proving independence of rational origin.

## Calculation on the torus

Suppose an inner translate $f$ of the given automorphism preserves the torus
and acts there by $t$. The torus-compatible isomorphism theorem, applied to
$f^{-1}$ and $t^{-1}$, supplies a root datum automorphism with weight action
$\chi\mapsto\chi\circ t^{-1}$. The hypothesis on simple roots and injectivity
of the root indexing imply that it preserves the base. Let $L$ be its pinned
lift and $u$ the induced automorphism on the torus. The quotient $fL^{-1}$
acts on the torus by $tu^{-1}$, which induces the identity on characters.
`SplitPinning.exists_adjointPoint_iff_mem_weylGroup` applies with the identity
Weyl element. Hence $fL^{-1}$ is inner and the projection of $f$ is the based
automorphism just constructed.

## Star action and order

The pinned lift of the projected automorphism is inner-equivalent to the
original geometric automorphism. The latter is a base change from $F$, so it
is fixed under the descent pullbacks. Inner equivalence survives pullback,
giving the inner discrepancy hypothesis of
`InnerFormStarForward.starAction_intertwine`. The pinned torus square and its
character formula now give commutation with the star action.

The iterated composition in `FiniteGeometricOuterOrder` agrees by induction
with the corresponding power in the automorphism group. The kernel calculation
therefore identifies its inner powers with the powers of the projection equal
to one. The composition and identity formulas use functoriality of base change
and the homomorphism laws of the projection.
