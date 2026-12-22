# A rational lift through the neutral fixed torus

In *A propos du lemme fondamental pondéré tordu*, §5.4, p. 152,
Waldspurger invokes [9], Lemma 3.2, with all topologically nilpotent
elements allowed. The proof in *L’endoscopie tordue n’est pas si tordue*
(15 May 2006), §3.2, p. 26, lifts the Lie algebra element along the
restriction of the torus quotient to the neutral fixed torus.
`DiagramPowerLiftStatement` is a group version of the lifting step for
the topologically unipotent factor.

Let \(S,U\) be tori over the local field and \(\pi:S\to U\) the
quotient by \(1-\beta\) on geometric points. Let \(w:W\to S\) be the
neutral fixed torus. Suppose \(\beta^m=1\) for a positive integer \(m\)
prime to the residue characteristic \(p\). View \(U\) as a maximal torus
in a connected reductive group \(H\). On the geometric points of \(H\)
use the topology of regular-function evaluation over the separable closure
with its valuation topology.

Suppose \(u\) is a Galois-fixed point in \(U\) with compact cyclic closure
and \(u^{p^n}\to 1\). Then \(u\) has an \(m\)-th root in its cyclic closure.
It also lifts to a Galois-fixed point of \(W\) under \(\pi w\).

Indeed, choose \(0\le e_n<m\) with \(1+e_n p^n\) divisible by \(m\).
The powers \(u^{1+e_n p^n}\) converge to \(u\) since only finitely many
\(e_n\) occur. The \(m\)-th powers of the compact cyclic closure form a
closed set containing this sequence. Every element of the cyclic closure
lies in the torus and is fixed by Galois since both conditions are closed.
Finally the norm for the period \(m\) factors through \(U\) by a
homomorphism \(r:U\to W\) over the local field with \(\pi w r=[m]\), as in
`DiagramFixedIsogenyStatement`. Apply \(r\) to the root.
