# Degree power factorization for weakly induced tori

Let \(K=F^{\mathrm{ur}}\) for a nonarchimedean local field \(F\),
and take the inducedness of \(T_L\) for some finite tame \(L/K\)
in the fixed separable closure. `nonemptyWeaklyInducedFactorization`
constructs an induced torus \(U\) together with maps \(i:T\to U\)
and \(j:U\to T\) whose composite is the power endomorphism \([d]\),
where \(d=[L:K]\).
It uses the compositum of the normal closure of \(L\) with a
finite Galois splitting field for \(T\) and applies the
character-lattice theorem `InducedPowerTransfer.exists_degree_power_factorization`
there.

The residue field of \(K\) has the same characteristic as that
of \(F\). The finite tame extension has degree prime to this
characteristic by `not_dvd_finrank_of_tame`. The record
`WeaklyInducedFactorization` stores the two maps, the degree,
its coprimality with the residue characteristic, and the identity
\(j\circ i=[d]\).

This gives the restriction and norm factorization used in the
proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition B.6.6, printed pp. 671–672 (PDF pp. 702–703), applied to
the tame extension of the weakly induced case in Proposition B.6.9.
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
