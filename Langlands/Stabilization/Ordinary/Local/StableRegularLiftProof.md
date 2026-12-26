# Stable lifting through the quotient of local tests

`stableRegularLift` proves `StableRegularLiftStatement`: near a fiber of a continuous geometric class parameter, the stable local test quotient is finite dimensional when the ordinary one is, and an ordinary germ maps the transposed span of stable evaluations at ambient strongly regular points onto the transposed local stable dual.

The proof uses the stable projection from `stableOrbitalMatching`. Its uniqueness identifies the given transfer with this surjection. Its rows preserve the parameter, so a test vanishing along the fiber filter projects to a test vanishing there. The induced map of the local quotients is surjective by lifting a representative. Thus `finite_local_transfer` gives finite dimension on the stable side from finite dimension on the ordinary side.

Choose a stable germ representative $h$ using `exists_germ`. Commutation with the given ordinary germ $g$ holds on the span of stable evaluations in some filter set $U'$. Inside the intersection of $U'$ and the prescribed $U$, take the preimage of one neighborhood of $c$. Restrict that preimage further to ambient strongly regular indices to form $W$.

Every nonzero row term has the same parameter as its index. Apply `stableRows_support` to the predicate of ambient strong regularity. This predicate is constant on geometric classes by `geometricRegularTransport`, so every nonzero row term is ambient strongly regular exactly when its index is. Consequently every term of the transposed row at a point of $W$ lies in the ordinary regular span on $W$. `map_regular_rows` extends this to the whole span by linearity.

Finally `leviOrbitalDetection` gives detection for stable tests on the ambient regular locus. By `IsGerm.map_regularSpan`, $h$ maps the stable regular span on $W$ onto the stable local dual. On this span $gT^*=T^*h$ by construction. Taking images proves the claimed equality.
