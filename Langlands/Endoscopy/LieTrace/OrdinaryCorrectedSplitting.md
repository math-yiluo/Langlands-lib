# Ordinary splitting from corrected Weyl representatives

`OrdinaryContext.SplittingFrame C Z f` records a conjugator \(h\) and torus
isomorphism in the simply connected cover at the regular chart \(Z\). For
each pinned root it specifies a unit \(A_j\) given by the differential of
an ambient root whose pullback is the transported pinned root. The units
satisfy the sign law and the Galois law twisted by prescribed Weyl elements
\(w_\sigma\). For every canonical Tits section \(n\) the projection of
\[
  h\,\mathrm{factor}(n,A,w_\sigma)\,\sigma(h)^{-1}
\]
must equal \(f(\sigma)\). The factor here is the product of the torus
correction with the chosen representative.

For the following implications assume that \(K\) is a separable closure
of \(F\) and is algebraically closed. The definition of a frame itself
does not require either condition.

Given a frame, `SplittingFrame.splitsOver` proves `C.SplitsOver Z f` when each
\(f(\sigma)\) is central. Indeed, it then commutes with the target torus,
so `Weil.Inner.mem_torusPoints_of_commute` puts it in that torus. The
description of the preimage torus lifts this membership to the displayed
product. Each compatible extension of the Lie algebra a-data agrees with
\(A\) on transported roots by the differential condition.

The auxiliary `Splitting.corrected_cocycle` also takes an explicit
`Infinite K` instance, obtained here from separable closedness.
Its proof refines the construction in
`Splitting.splittingInvariant` to retain the displayed formula. In
`coset_of_factor`, torus membership of the product determines the coset
of \(h^{-1}\sigma(h)\) by cancellation and conjugation by a normalizer
element. Thus the prescribed Weyl elements satisfy the twisted
multiplication rule. The sign and Galois laws give the product rule for
the corrected representatives, hence the cocycle law after conjugation.
Local constancy follows from local constancy of the orbit of \(h\) and
uniqueness of the Weyl element of the coset. Finally `cocycle_eq` identifies
the formula with the defining expression for a splitting cocycle.
