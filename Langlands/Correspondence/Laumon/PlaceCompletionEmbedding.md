# Embedding a separable closure with prescribed valuation center

Let \(R\) be a Dedekind domain with fraction field \(K\), and let \(\Omega\)
be a separable closure of \(K\). If a valuation on a separably closed
overfield \(L\) of \(K\) is integral on \(R\) and has center \(p\) there,
`exists_separableClosure_equiv_at_place` identifies \(\Omega\) with
the relative separable closure of \(K\) in \(L\) so that the valuation
has the prescribed center \(Q\) over \(p\) on the integral closure
\(B\) of \(R\) in \(\Omega\).

The proof starts with any isomorphism of the two separable closures.
Integrality maps \(B\) into the valuation ring, and reduction defines
a prime \(P\) of \(B\) above \(p\). The invariants of \(B\) under
\(\operatorname{Gal}(\Omega/K)\) are \(R\) by Galois descent and the
integral closedness of \(R\). The group acts continuously on the
discrete ring \(B\) because each element lies in a finite extension.
The profinite transitivity theorem
`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` therefore
conjugates \(P\) to \(Q\). Precomposition by the inverse conjugating
automorphism gives the required isomorphism and preserves the weak
valuation bound on all of \(B\). This is the infinite form of the
transitivity on primes in Serre, *Local Fields*, Chapter I, §7,
Proposition 19.
