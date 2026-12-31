# Compact adjunction on open sets and imaginary fibres

Fix two parabolics \(P,Q\) with Levi \(M\), a subgroup \(K\), a measure
\(\mu\) on the ambient group and an invariant positive form \(b\) on the
space of a representation \(\rho\) of \(M\). Use the same vector space
for the inducing representations \(\pi_s\). Write
\(s^*=-\overline{s}\), coordinate by coordinate. The form \(b\) is
conjugate linear in its first variable. Write \([f,g]_P\) for the set
integral of \(b(f(k),g(k))\) over \(K\) against \(\mu\). The brackets
inherit conjugate linearity in the first variable when the integrands
are integrable, as for compact \(K\) in the Hausdorff Borel setting
with \(\mu\) finite on compacts. The predicate below requires only
equality of the two set integrals. In Lean a nonintegrable function
has integral zero, so additivity need not hold in that generality.

`SameLeviFamily.ReflectedCompactPair` asks for a nonempty open set of
parameters on which
\[
 [J_s(P,Q)f,g]_Q=[f,J_{s^*}(Q,P)g]_P
\]
for all sections \(f\) at \(\pi_s\) and \(g\) at \(\pi_{s^*}\).
The first argument of each operator names its source. For unramified
twists of a smooth \(\rho\), `ReflectedCompactPair.of_paired` obtains
this condition by applying `PairedIntegrals.compact` on the open set,
with height data for both parabolics and a left invariant measure
that is s-finite and finite on compacts. The paired integral hypothesis
includes the exchange of integration variables.

## Continuation to regular imaginary points

`IsCompactAdjoint.of_two_curves` treats two one-variable families.
Assume flat extensions, meromorphic entries, holomorphy at zero,
compactness of \(K\) and finiteness of \(\mu\) on compacts. Extend the
two sections at zero to flat families. Pair each transformed family
against the opposite section at zero in the first slot. The resulting
scalar functions \(x,y\) are meromorphic and continuous at zero.
Flatness on \(K\) and the adjunction at points accumulating at a
complex number \(a\) give \(x(z)=\overline{y(-\bar z)}\) there.
Meromorphic uniqueness gives equality on a punctured neighbourhood
of \(a\). `SmoothModel.Wall.eq_reflect_of_meromorphic` then gives
equality at zero, yielding the compact adjunction there.

`ReflectedCompactPair.on_imaginary` assumes `MeromorphicOn` for a set
of parabolics containing \(P,Q\), flat extensions and the two Iwasawa
decompositions with \(K\). It multiplies the two entire denominators
to obtain one entire \(D\) nonzero somewhere. Let \(t=t^*\) with
\(D(t)\ne0\), and choose \(a\) in the open set of adjunction. Use
\[
 X(z)=t+z(a-t),\qquad Y(z)=t+z\overline{(a-t)}.
\]
Both curves start at \(t\), and \(Y(-\bar z)=X(z)^*\).
The entries pulled back along these curves are meromorphic and
holomorphic at zero. Since \(X(1)=a\), the preceding argument gives
adjunction at \(t\). The open set need not meet the imaginary locus.

## Tests on real directions

`ReflectedCompactPair.dense_adjointTests` takes a compact open \(K\)
in a second countable group, its normalized Haar measure, unramified
twists and height data. Fix **any** imaginary \(t\). On the lines
\(\sigma(z)=t+zv\), assume for a dense set of real directions \(v\)
that the forward and reverse scalars have equal absolute values at
points \(z=ix\) with nonzero real \(x\) accumulating at zero.

By `dense_real_ne` applied to the translate of \(D\), the directions
with \(D(t+v)\ne0\) form a dense open set. For each such direction
the one-variable identity theorem gives \(D(\sigma(z))\ne0\) on
a punctured neighbourhood of zero. Intersecting the two direction
sets leaves a dense set. The imaginary points testing the norms
therefore also test compact adjunction. `CompactRestriction.exists_embedding`
puts both section spaces at \(\sigma(0)\) in the same Hilbert space
`CompactRestriction.Space` for every direction. Evaluating the flat
picture operators on \(K\) gives exactly `CompactTesting.AdjointTests`
for these embeddings, with the target embedding injective.

This is an internal reduction for the use of adjoints in the regularity
argument for Arthur's normalization (2.3.8). It separates continuation
of the unnormalized integral pairing from the scalar norm comparison.
It makes no assertion that the given representatives of the meromorphic
entries satisfy adjunction at zeros of \(D\).
