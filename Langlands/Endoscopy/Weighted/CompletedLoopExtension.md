# Detecting a positive loop in an ambient model

Let $K$ be finite, $\Omega$ an algebraic closure and $F=K((t))$. Suppose
$e:L\simeq_F\Omega((t))$ identifies the two valuation rings. Take a group
$G$ on the power series disc with generic identification $i:J\simeq G_F$,
a homomorphism $f:J\to H$ and an integral model $M$ of $H$ over the
valuation ring of $F$. Assume there is a universally closed scheme map
$j:G\to M$ agreeing with $f$ on generic points via the specified generic
identifications. This hypothesis applies in particular to a compatible
closed immersion.

`CompletedLoops.branchPoints_integral` proves, for $x\in J_L(L)$, that
$f_L(x)$ belongs to the integral subgroup of the base change of $M$ if and
only if `branchPoints` carries $x$ to a positive loop of $G$. This gives the
integral comparison at any place where the model map is available.

## Proof

Write `Extends A` for existence of a morphism from the spectrum of $A$
restricting to the given morphism from the spectrum of its fraction field.
A map lifting the underlying scheme point automatically has the required
base map to an affine base. Indeed two such base maps agreeing generically
agree on rings by injectivity of the inclusion into the fraction field.
This proves `extends_iff` for points over the base, and applied to the disc
it gives `loop_iff_extends`.

For a base-changed integral model the extension test is applied to the
coefficient point composed with the generic identification and the first
pullback projection. This follows from the integral model's description of
its coefficient image as the image of change of rings on sections.
`transport_map` commutes coefficient transport with $f$ by naturality.
Transport preserves the ambient integral image since $e$ identifies the
valuation rings. The generic compatibility square now turns the ambient
extension test into extension of the composite with $j$.

For a valuation ring, extension of the composite implies extension of the
original point by the existence part of the valuative criterion for $j$.
The converse is composition. This proves `ambient_iff`. Finally the
isomorphism from the power series disc to the spectrum of the valuation
ring of $\Omega((t))$ respects the generic maps by `laurentPicard`, so it
identifies the two extension tests.
