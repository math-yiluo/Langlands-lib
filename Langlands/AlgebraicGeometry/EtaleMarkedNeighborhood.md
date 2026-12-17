# Retaining a chosen lift in an étale neighborhood

For a cocharacter modification as in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §5.5.1, printed p. 98, a chosen lift of the mark
selects a torus identification. To use étale excision one needs a
neighborhood with just that lift over the marked section. This is a
general construction with a closed subscheme.

Let \(z:Z\to S\) be a closed immersion and \(e:E\to S\) étale. Given
\(a:Z\to E\) lifting \(z\), `EtaleMarkedNeighborhoodStatement` asserts
that there is an open \(V\) in \(E\) with underlying set
\[
  e^{-1}(S\setminus z(Z))\ \cup\ a(Z).
\]
The lift factors through \(V\) by a map \(t\). The composite
\(V\to S\) is étale, and its pullback to \(Z\) is identified via
\(t\) with the identity of \(Z\). For any open immersion identifying
its source with the complement of \(z(Z)\), the pullback of \(V\)
to the reduced closed complement is also an isomorphism. This last
form matches the condition in `FppfTorsor.EtaleExcisionStatement`.

The underlying observation is that a section of an étale morphism is
an open immersion. Inside the closed subscheme \(E\times_S Z\) the
chosen section is therefore open. Removing its closed complement from
\(E\) retains the section with its scheme structure, even for a
nonreduced mark.
