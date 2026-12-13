# Proof of integrality for the ordered norm

`KottwitzPointCount.virtualLatticeNorm` proves `VirtualLatticeNormStatement`.
The argument follows the lattice step in Kottwitz, *Points on some Shimura
varieties over finite fields*, proof of Lemma 18.1, printed p. 438, in the
right action convention of `HarrisKottwitzVirtualRealization`.

Let \(N_i\) be the ordered product of the first \(i\) twists of \(\delta\).
Induction gives \(\Phi^i(x)N_i=\sigma^i(x)\). In the successor step apply
the induction hypothesis to \(\Phi(x)\) and multiply on the right by
\(\sigma^i(\delta)\). This cancels the last inverse factor. At \(i=r\)
the coefficient automorphism is the identity. Iterating the lattice
inclusion now writes every \(y\in\Lambda\) as \(\Phi^r(x)\) for some
\(x\in\Lambda\). Hence \(yN_r=x\in\Lambda\).

Restrict right multiplication by \(N_r\) to the finitely generated lattice.
`LinearMap.exists_monic_and_aeval_eq_zero` gives a monic polynomial \(q\)
annihilating this endomorphism. The proof checks on monomials and sums
that its evaluation at a lattice vector \(x\) is \(xq(N_r)\), using
centrality of scalars. Vanishing extends by linearity to the full span
over the coefficient field. Taking \(x=1\) gives \(q(N_r)=0\).
