# Rational twisted Jordan decomposition

`CorrectedJordanStatement` gives Waldspurger, *L’endoscopie tordue
n’est pas si tordue*, manuscript of 15 May 2006, §5.2 (4), p. 56,
in the rational chart `rationalTwist α`. Its hypotheses on the
pinning and the integral correction over \(F^{\rm nr}\) are those
of `FiniteCorrectionStatement`. In particular the finite-order
automorphism \(\tau\) preserves the selected split pinning,
\(\tau=\operatorname{Int}(t)\circ\alpha\) there, and each Galois
difference \(\sigma(t)t^{-1}\) belongs to the coroot subgroup.
The ground field has characteristic zero and satisfies
`WaldspurgerGroupBound F G`.

The conclusion supplies a finite unramified Galois subextension
\(E/F\) and a point \(y\in G(E)\) extending to \(t\). It retains
integrality for every prolongation of the valuation and the identity
of automorphisms over \(E\). In `CorrectedJordan` the ordinary group
embeds in the identity component of
\(A=G(E)\rtimes\langle\tau\rangle\), and the twisted chart sends
the rational coordinate \(x\) to \(j(x)=(x y^{-1},\tau)\). The
topology uses the module topology on \(E\) and the discrete topology
on the component group. The orders in `IsPinnedChart` are the order
of \(\tau\) and the order of the absolute Weyl group.

For every \(\delta\) with compact cyclic closure in this overgroup,
there is a unique twisted rational factor \(\xi\) and ordinary
rational factor \(g\) with \(\delta=g\xi=\xi g\), \(j(\xi)\) of
order prime to \(p\), and \(g\) topologically unipotent. Their
images are the two unique ambient Jordan factors and belong to
the cyclic closure. Conjugation by rational group elements acts
on both factors, and the stabilizer is the intersection of their
stabilizers. These last assertions express the uniqueness argument
of §5.2 in the bitorsor notation of `Weighted.TwistedJordan`.
