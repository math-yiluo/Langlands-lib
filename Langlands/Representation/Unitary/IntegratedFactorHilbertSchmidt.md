# Hilbert–Schmidt operators on an irreducible product factor

## Setting

The common data of the proposition and of the theorem are the following. The sets \(G\), \(D\) and \(A\) each carry a group structure and a topology. On \(D\) the group operations are continuous; on \(G\) and \(A\) no compatibility between the group structure and the topology is assumed. The map \(e\colon A\simeq G\times D\) is a multiplicative homeomorphism: a group isomorphism that is also a homeomorphism. The spaces \(G\) and \(D\) carry measurable structures, and \(A\) carries its Borel σ-algebra and is second countable.

Let \(\pi\) be an action of \(A\) on a complex Hilbert space \(S\) by bounded operators that is norm preserving, \(\|\pi(a)x\|=\|x\|\), and strongly continuous: every orbit map \(a\mapsto\pi(a)x\) is continuous. Let \(\sigma\) be a norm-preserving action of \(G\) on a complex Hilbert space \(E\), and let \(j\colon E\to S\) be a bounded linear map.

The measures \(\mu\) on \(G\), \(\eta\) on \(D\) and \(\nu\) on \(A\) are parameters. The test \(f\colon G\to\mathbb C\) is integrable for \(\mu\), and every orbit map \(g\mapsto\sigma(g)x\) is almost everywhere strongly measurable for \(\mu\). These two conditions define the integrated operator \(\sigma(f)=\int_G f(g)\sigma(g)\,d\mu(g)\).

## Statement

For these data, `IntegratedFactorHilbertSchmidtStatement` is the implication with the following premises.

- \(\sigma\) is topologically irreducible.
- \(j\) is nonzero.
- \(j\sigma(g)=\pi(e^{-1}(g,1))j\) for all \(g\in G\).
- \(e^{-1}\) carries the product measure \(\mu\times\eta\) to \(\nu\) (it is measure preserving).
- For every compact open subgroup \(K\) of \(D\), with \(1_K\) its indicator, the function \(w_K(a)=f(e(a)_1)\,1_K(e(a)_2)\) on \(A\) has a Hilbert–Schmidt integrated operator \(\pi(w_K)\) whenever it is integrable for \(\nu\).

The conclusion is that \(\sigma(f)\) is Hilbert–Schmidt.

Besides these data, the proposition assumes the following instance hypotheses: \(D\) is Hausdorff, locally compact, totally disconnected and second countable; the measurable structures of \(G\) and \(D\) are their Borel σ-algebras; \(\mu\) is σ-finite; and \(\eta\) is a Haar measure on \(D\). The theorem `integratedFactorHilbertSchmidt` proves this implication.

The helper `exists_second_factor_haar` supplies the measure compatibility in a separate setting. It assumes that \(G\) and \(D\) are locally compact second-countable topological groups and that \(A\) is a topological group, all with Borel σ-algebras. For Haar measures \(\mu\) on \(G\) and \(\nu\) on \(A\) it gives a Haar measure \(\eta\) on \(D\) such that \(e^{-1}\) carries \(\mu\times\eta\) to \(\nu\).

## Proof

Choose \(x\) with \(jx\ne 0\). The orbit map \(d\mapsto\pi(e^{-1}(1,d))jx\) is continuous by strong continuity of \(\pi\), so the set of \(d\) with \(\|\pi(e^{-1}(1,d))jx-jx\|<\|jx\|/2\) is an open neighbourhood of the identity of \(D\). Van Dantzig's theorem for the Hausdorff, locally compact, totally disconnected group \(D\) gives a compact open subgroup \(K\) inside this neighbourhood. The integral of the orbit over \(K\) is nonzero, since it lies within \(\eta(K)\|jx\|/2\) of \(\eta(K)jx\) and the Haar mass \(\eta(K)\) is positive and finite.

Let \(B=\int_K\pi(e^{-1}(1,d))\,d\eta(d)\) be this averaging operator on \(S\), so \(Bjx\ne 0\). It commutes with \(\pi(e^{-1}(g,1))\) for every \(g\in G\), so the composite \(J=Bj\) is again a nonzero intertwiner from \(\sigma\) to the restriction of \(\pi\) to \(G\). Both actions preserve inner products, so \(J^*\) is an intertwiner and \(J^*J\) commutes with \(\sigma\). The bounded Schur lemma makes \(J^*J\) a scalar, nonzero because \(J\ne 0\). This gives a bounded left inverse \(L\) of \(J\).

The function \(w_K\) is integrable for \(\nu\), by the measure-preserving map and integrability of \(f\) and \(1_K\). Fubini's theorem for the product measure gives \(\pi(w_K)j=J\sigma(f)\). Thus \(\sigma(f)=L\pi(w_K)j\), and the two-sided ideal property of Hilbert–Schmidt operators gives the claim.
