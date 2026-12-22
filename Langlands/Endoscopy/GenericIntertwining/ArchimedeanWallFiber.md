# Constancy on wall fibers

Let \(w:P\to Q\) be a Weyl lift, let \(H\) lie in the split part of
\(P\), and suppose that `w.HeightAlong H` holds. This says that for every
point \(z\) of the integration quotient, the Iwasawa height \(h_w(z)\)
belongs to the real span of \(H\). The wall coordinate of a parameter
\(\nu\) is \(\nu(H)\).

`HeightAlong.inPicture_eq` compares two operators realizing the Weyl
integrals with the same measure, for the same inducing representation
and for two parameters with equal wall coordinates. Their linear maps
between any two fixed pictures coincide on **all smooth sections**.
Indeed, it suffices to evaluate the output at compact elements \(k\).
Transport of the output has no effect there. For input picture \(x\),
transport of the input introduces a factor
\[
  \exp\big((x-\nu)(h_w(z))\big)
\]
because left multiplication by \(k\) preserves the height. This factor
is the same for the two parameters, so the integrands agree.

`Continuation.inPicture_eq_of_wall` gives the same conclusion for the
values of two continuations, each at a point of its own regular domain.
The two systems of clearing denominators can differ. Translate the first
parameter space by \(\nu'-\nu\) to match the specified points. The
translation preserves the scalar weight and hence the interior of its
integrability region, as shown by `HeightAlong.mem_initial`. Surjectivity
ensures that no nonzero entire denominator becomes identically zero.
The integral comparison applies on the nonempty open initial region.
The identity principle for meromorphic functions extends each scalar
Hilbert test to the intersection of the regular domains after translation.
The continuous dual and the injective Hilbert embedding separate the
outputs.

`Continuation.family` packages the same values and domain for the
meromorphic product calculus. `Continuation.family_fromIntegral` records
their integral realization in the initial region. These are consequences
of the shifted continuation and compact-picture constructions. The fiber
comparison does not assert that the regular domain itself is a union of
wall fibers.
