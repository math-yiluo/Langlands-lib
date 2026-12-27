# Rational Bruhat representatives for opposite induction

In `ComponentEuler.FixedWeyl.Rational`, take a rational realization `R`
matching the connected terminal family, a standard source indexed by
the retained roots \(J\), and a section \(n\) of the relative Weyl quotient.
Write \(v\) for `longestRep (system R) J` and \(m=n(v^{-1})\).
`Opposite` requires the source parabolic of the induction chart to be
the transport by `R.equiv` of \(mP_Jm^{-1}\).

For the removed face \(s\), `bijective` uses the ordinary rational Bruhat
bijection for \(P_{s^c}\) and \(P_J\), inverts the minimal Weyl indices,
and translates the source by \(m\). With the inverse convention in
`FixedWeyl.Bruhat` the resulting representative before transport is
\[
  r(w)=n(w^{-1})m^{-1}.
\]
Thus \(r(v)=1\) for every choice of section. The auxiliary `retainedRoots`
uses the same order on the simple roots as the removed-root complex.

`Acts` requires transport of normalizer points by the outside automorphism
to induce the specified Weyl automorphism. Given also `Diagram`, which
implies that \(v\) is fixed, `equivariant` compares the two representatives
on the quotient using \([r(w)]=w^{-1}v\). The discrepancy is in the kernel,
so its conjugate by \(m^{-1}\) belongs to the standard Levi, proving
membership in the opposite source. `bruhat` combines these facts.

This is an internal step in comparing the disconnected complex of
AGIKMS §§B.4–B.5 with the opposite induction formula of Theorem B.2.3(5)
in the setting of Proposition B.3.2(2a). It concerns the indexing of
the geometric terms and assumes the indicated chart compatibilities.
