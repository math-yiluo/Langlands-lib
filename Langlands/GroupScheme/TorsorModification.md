# Torsor modification by an overlap section

The cocharacter construction in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§4.10.3 and 5.5.1, printed pp. 72 and 98, requires
torsors on the curve that also make sense in a family. This statement
isolates the gluing operation. In the application \(U\) omits the
marked section, \(D\) is an étale neighborhood splitting the torus
there, and \(g\) is a cocharacter evaluated on a local equation of the
section, which is a unit on the overlap.

For a left \(G\)-torsor \(P\) over \(S\), maps \(i:K\to U\) and
\(j:K\to D\) over \(S\), and \(g\in G(K)\), `IsModification i j g P`
means that there are frames \(s\in P(U)\) and \(t\in P(D)\) satisfying
\[
  j^*t=g\cdot i^*s.
\]
In the right action convention obtained by inversion, the frame on
the étale piece is the frame on the open piece translated by \(g^{-1}\).

`TorsorModificationStatement` takes \(G\) flat and locally of finite
presentation over \(S\), embedded as an open subgroup of an affine
group over \(S\). Assume \(U\to S\) is an open immersion, \(D\to S\)
is étale and becomes an isomorphism over the reduced closed complement,
and \(K=U\times_S D\) via \(i,j\). The conclusions are as follows.

* Every overlap section gives a modification. Between any two such
  torsors with specified frames for the same \(g\) there is a unique
  equivariant isomorphism carrying both frames to the corresponding
  frames.
* Left multiplication of \(g\) by a section extending to \(D\) can
  be absorbed by a change of the frame on \(D\).
* Pullback along any \(T\to S\) gives a modification for the pulled
  back data.

The first assertion is the trivial-piece case of étale excision in
`Langlands.GroupScheme.TorsorEtaleExcision`. The last assertion
allows a single global torsor to realize the corresponding
modifications in every geometric fibre.
