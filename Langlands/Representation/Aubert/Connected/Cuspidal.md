# Full support size is cuspidality

For the connected group over a nonarchimedean local field, `cuspidalProperty` combines finite length with `IsCuspidal` from `General.SupportCategory`. It asks that the normalized Jacquet modules for all proper subsets of the simple relative roots vanish. This identifies the factors of the Levi product in the support-wise construction motivated by Cheng–Kaletha, arXiv:2607.10660v1, proof of Proposition 3.8.3, pp. 42–43.

For a finite-length object of support size $t$, `rationalStandardJacquet_rank` puts its normalized Jacquet module for a subset $K$ on the same stratum of the Levi in rational coordinates. This Levi has $|K|$ simple roots by `levi_card`. If $|K|<t$, `rationalAubertRank_zero_of_lt` forces the Jacquet module to vanish. The change to Levi coordinates retains its carrier. In particular all objects of full support size are cuspidal.

Conversely take an irreducible subquotient of a finite-length cuspidal object. Choose a cuspidal series for it by `rationalAubertSeries_exists`. Irreducible Jacquet detection gives a nonvanishing Jacquet module for an associated subset. Jacquet vanishing passes to subquotients, so this subset must be the entire simple system. Association preserves cardinality. This proves `full_rank_eq_cuspidal` for every finite-length object, including when the simple system is empty.

`leviCuspidalEquivalence` applies this equality to each coordinate of `LeviFamily`. It is the identity on underlying representations and morphisms, with only the proof of the object property changing. For the empty subset the Levi has no simple roots and the vanishing condition is vacuous.
