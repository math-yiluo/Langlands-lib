# Cartan coordinates of the centralizer of a compact element

`commute_cartanMap_iff` uses the uniqueness of the Cartan decomposition.
For `t ∈ K`, conjugation takes `k exp X` to
`(t k t⁻¹) exp(Ad(t) X)`, where `t k t⁻¹` belongs to `K` and `Ad(t) X`
belongs to `𝔭`. Thus an element commutes with `t` exactly when its two
coordinates are fixed under the corresponding actions.

`isCompact_centralizer_of_fixed_pSpace_eq_zero` applies this criterion when
the only `Ad(t)`-fixed vector in `𝔭` is zero. Then the centralizer is a closed
subset of the compact subgroup `K`. This is a consequence of the uniqueness
in Wallach, *Real Reductive Groups I* (1988), Lemma 2.1.5, printed p. 44,
and Theorem 2.1.8(1), printed p. 46.
