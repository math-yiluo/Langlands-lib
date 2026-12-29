# A transverse slice and uniform shifts at a fixed level

`levelSlice` and `levelShift` prove the two statements of `AdjointSlice`.
Both use the strict derivative of the same map, with no regularity condition
on the base point \(z\).

Write \(M\) for the compact open additive subgroup defining the level.
The lemma `AdjointSlice.near_one` shows that every group element sufficiently
close to the identity acts by a level symmetry in \(\Gamma\). Continuity of
the action and compactness of \(M\) give \(gM\subseteq M\) near the identity.
Applying this also to \(g^{-1}\) gives equality. The hypothesis on \(\Gamma\)
then supplies an additive homeomorphism realizing the action.

For an exponential chart \(e\) with \(e(0)=1\), put
\[
  f(s,v)=e(v)^{-1}\cdot s,\qquad D=\operatorname{ad}(z).
\]
In `AdjointSlice.both`, a faithful representation gives a matrix norm on
the Lie algebra and a chart in which the group exponential is the matrix
exponential. Equivariance of the differential of the representation and
its compatibility with commutators allow
`WeylExpChart.hasStrictFDerivAt_orbit` to identify the strict derivative
of \(f\) at \((z,0)\) with \((u,v)\mapsto u+Dv\).

* `AdjointSlice.slice` restricts the first variable to \(z+w\) with \(w\in W\).
  The derivative at the origin is onto because \(W\) complements the image
  of \(D\). The surjective strict derivative theorem therefore gives a
  neighborhood of \(z\) in the image even when \(w\) is confined to the
  prescribed neighborhood of zero and \(e(v)\) is close enough to preserve
  \(M\). If \(y=f(z+w,v)\), acting by \(e(v)\) sends \(y\) to \(z+w\).
* `AdjointSlice.shift` writes the tangent direction as \(t=Dv\). Compare
  \(f(s,av)\) and \(f(s,0)\) as \((s,a)\to(z,0)\). The inputs differ by
  \((0,av)\), which is \(O(a)\). Strict differentiability thus gives
  \(r=f(s,av)-s-at=o(a)\) jointly in \(s,a\). Consequently \(a^{-1}r\)
  tends to zero and lies in \(M\) eventually. At the same time
  \(e(av)^{-1}\) preserves \(M\). Taking a product neighborhood gives a
  single neighborhood of \(z\) valid for all sufficiently small \(a\).
  For \(a\ne0\) the action sends \(s\) to \(s+a(t+a^{-1}r)\), and for
  \(a=0\) it fixes \(s\).
