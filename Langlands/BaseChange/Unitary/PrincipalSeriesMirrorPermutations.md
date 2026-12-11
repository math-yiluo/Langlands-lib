# Permutation elements of the similitude group

Let `C` be a similitude model with antidiagonal form. A family of permutations
`σ = (σ_w)_{w ∈ W}` of the coordinates `Fin n` is a *mirror family* (`IsMirrorFamily`) if
`σ_w̄(i) = σ_w(ī)‾` for all `w` and `i`, where `ī = n - 1 - i` is the reversal `Fin.rev`.
Mirror families form a group (`isMirrorFamily_one`, `IsMirrorFamily.mul`,
`IsMirrorFamily.inv`).

* `permPi σ` is the family of permutation matrices of the `σ_w`; for a mirror family it is
  fixed by the twist of families (`twistPi_permPi`), since the antidiagonal form conjugates the
  permutation matrix of `σ` to that of `i ↦ σ(ī)‾`.
* `permElement hσ` is the element of `C.G` with multiplier `1` and components `permPi σ`
  (`toPi_permElement`, `multiplier_permElement`, `twistPi_toPi_permElement`).
* Conjugation by a permutation element permutes the entries of every component:
  `(s⁻¹ g s)_w(i, j) = g_w(σ_w i, σ_w j)` (`toPi_permElement_conj_entry`) and
  `(s g s⁻¹)_w(i, j) = g_w(σ_w⁻¹ i, σ_w⁻¹ j)` (`toPi_permElement_conj_entry'`).
* `permElement_mem_normalizer`: a permutation element normalizes the diagonal torus `C.T`.
* `permElement_mem_K`: it lies in the hyperspecial level `C.K` (the entries `0` and `1` are
  integral).
* `permRepresentative hσ` is the permutation element as a Weyl representative of the
  principal-series Borel data `C.principalSeriesBorel`.
* `mem_intertwiningRadical_perm`: an element `u` lies in the intertwining radical
  `U ∩ s Ū s⁻¹` of `s = permRepresentative hσ` exactly when `u ∈ C.N` and
  `u_w(σ_w i, σ_w j) = 0` for all `w` and `i < j`; that is, `u` is upper unipotent and supported
  on the pairs of coordinates whose order `σ_w⁻¹` reverses.
