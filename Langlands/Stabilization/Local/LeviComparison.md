# Changing the adjoint quotient in twisted Weil cohomology

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1251–1252, compare the dual parameters obtained by
working in a Levi subgroup and in the ambient group. `LeviComparison.Statement`
is the two-part lemma there, in coordinates on the common dual torus.

Write \(T\) for that complex torus, \(Z_G\) for `dualCentre D` and
\(Z_M\) for `WeightedCharacters.leviCentre D S`, where \(S\) is a subset
of the simple indices. Let \(W\) be a topological group with a surjection
\(q:W\to\Gamma\) onto a finite group. In the local application these are
the Weil group and the Galois group of a splitting field. The action
\(\sigma\) on the root datum commutes with the based automorphism
\(\theta\). `LeviAction` requires that it preserve \(Z_M\) and that on
\(Z_M\) each translated simple coroot evaluation be some simple coroot
evaluation. This is the coordinate condition used for the induced torus
\(Z_M/Z_G\). A Levi Weyl twist acts trivially on the Levi centre.

Both complexes have first term \(A=T/T^{\theta,0}\) and differential
induced by \(1-\theta\). Their second terms are \(B_G=T/Z_G\) and
\(B_M=T/Z_M\). `TwistedTerms.terms` gives the first complex and
`leviTerms` the second. Each uses `WeilLocalization.Cocycle`, with a
continuous first coordinate \(u\) and a second coordinate \(b\) satisfying
\(\sigma(q(w))b=b\,d(u(w))\). The set `Classes` imposes the usual
cochain equivalence and also allows multiplying \(b\) by a point of
\((B^\Gamma)^0\). This component uses the quotient topology and the
subspace topology on fixed points.

1. `project` keeps \(u\) and projects \(b\) from \(B_G\) to \(B_M\).
   It induces an injective map on `Classes`.
2. Suppose a Levi pair lies over a prescribed continuous cocycle \(a\)
   in \(Z_G\). Explicitly, `Over` means that there is a lift \(t\in T\)
   of its second coordinate with
   \[
     (1-\theta)u(w)=a(w)\,\sigma(q(w))(t)/t .
   \]
   This expresses cohomology with \((a,1)\) in the complex
   \(T\to B_M\). Then the Levi pair lifts to a pair for \(G\), with
   exactly the given projection and with central class \([a]\) in
   the sense of `CentralImage.Image`.

The second clause gives a lift before imposing either equivalence.
The comparison concerns the dual parameters. Identifying them with
characters of the geometric parameter space also uses local duality.
