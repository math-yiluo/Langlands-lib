# Local Whittaker forms and the global Whittaker coefficient on `P_S · G^S`

The module `Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning` works with the
number field cover of `GL_{r+1}(𝔸_K)` of Kazhdan and Patterson, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and a lift `σ` of the
rational points. Let `v` be a finite place, `S` a finite set of places containing `v`, `P̃_v` the
preimage of the mirabolic subgroup in the local cover at `v`, and `π` a smooth representation of
`P̃_v` on a complex vector space `V`. Let `T` be a linear map from `V` to continuous functions on
the adelic cover that are left invariant under `σ`, with `T (π g x) e = T x (e * j_v g)`, where
`j_v` is the inclusion `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` of the local cover. The
main theorem says: every Whittaker form `ℓ` of `π`, for any nontrivial character `ψ_v` of `K_v`,
that vanishes on the kernel of `T` also vanishes on every vector `x` such that the Whittaker
coefficient of `T x` vanishes on the elements of the cover over `P_S · G^S`. Here `P_S` is the
product of the mirabolic subgroups of `GL_{r+1}(K_w)` over the places `w` of `S`, `G^S` is the
adelic group away from `S`, and the Whittaker coefficient is taken for a nontrivial continuous
character `ψ` of `𝔸_K` trivial on `K`. Nothing relates `ψ_v` to the component of `ψ` at `v`.

## Source and route

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.2, pp. 126–127)
prove part (b) of their Theorem II.2.5 with `S = {v : |n|_v < 1}`. On p. 126 they factor
`V_θ = V_{0,S} ⊗ V^S` and, for a generator `λ^S` of `Wh(V^S)`, find `λ_S ∈ Wh(V_S)` such that
the global Whittaker functional takes the value `λ_S(x') λ^S(y)` on `x' ⊗ y`. Extending the local results to the semilocal case, they obtain an
embedding `j : ind(θ × ε) ⊗ Wh(V_S)' → V_S` of `P̃_S Z̃_S`-modules. If `dim Wh(V_S) > 1`, a
nonzero `l ∈ Wh(V_S)'` with `⟨λ_S, l⟩ = 0` gives a `P̃_S Z̃_S`-subspace `U_S` of `V_{0,S}` on which
`λ_S` vanishes (p. 127). The subspace `U_𝔸 = U_S ⊗ V_cusp^S` is stable under `P̃_𝔸 Z̃_𝔸`, where
`V_cusp^S` is the sum over the nonarchimedean places `w ∉ S` of the subspaces
`T_w ⊗ V^{S ∪ {w}}` of `V^S`. The Fourier expansion of p. 126 gives `θ(J(u)) = 0` for
`u ∈ U_𝔸`, so `g ↦ θ(g, J(u))` vanishes on `P_K Z_K \ P̃_𝔸 Z̃_𝔸`. By density, `θ(g, J(u)) = 0`
for all `g`, and `U_𝔸` generates a proper subspace of `V_θ`. This contradicts the irreducibility
of `V_θ`.

This module proves a derived statement of the same kind by a different route; the source does not
display it. The vanishing of the Whittaker coefficient on `P̃_S · G^S` is the hypothesis. The
source takes its cuspidal piece at the places outside `S`. Here it is produced at the one place
`v ∈ S`, inside the subspace of vectors satisfying the hypothesis, by the mirabolic rank argument
of the module `KPMirabolicRankStep` (`MirabolicRank.exists_translatesInCuts`). On p. 123 Kazhdan
and Patterson recall, as the analogue of Bernstein and Zelevinsky's 3.5, a filtration of a local
representation restricted to `P̃` whose bottom piece is cuspidal along the lifted radicals. The vanishing theorem for a cuspidal
piece, `CompatibleBorelLift.eq_zero_of_cuspidalPiece` (module
`Langlands.Covering.GenuineCuspidalWhittaker.LocalCuspidalPiece`), stands in for the Fourier
expansion. The semilocal density of the module `AdelicSemilocalVanishing` stands in for the
density step. The module does not prove part (b) of Theorem II.2.5. That needs, in addition,
the factorization of `V_θ` and of its Whittaker functional over `S` and its complement, which the
module does not state.

## Declarations

All declarations are in the namespace `Langlands.KazhdanPatterson`.

* `borelWhittakerCoefficient_mul_right U ψ φ h e`: for every lift family `U` of the block
  unipotent radicals, the Whittaker coefficient of the right translate `x ↦ φ (x * h)` at `e` is
  the Whittaker coefficient of `φ` at `e * h`. Each twisted block average of
  `borelWhittakerCoefficient` integrates `φ (u(X) e)` over `X`, which commutes with right
  translation; the proof is induction along the list of block shapes.
* `exists_whittakerForm_ne_zero_cuspidal_span σ D hn ψ π hsm ℓ hℓ0 hℓ` (local, over a
  nonarchimedean local field `F` with `(n : F) ≠ 0` and a cover `σ` of `GL_{r+1}(F)` by the `n`-th
  roots of unity): let `π` be a smooth representation of `kpMirabolicPreimage σ` and `ℓ` a nonzero
  form transforming under the canonical lift of the upper unipotent group by the character
  `ψ(∑ u_{i,i+1})` (`MirabolicRank.IsWhittakerForm` for `kpMirabolicCover σ D hn`). Then some `x`
  with `ℓ x ≠ 0` has a `P̃`-span `W` such that, for every two-block shape `(a, b)` with `a, b > 0`,
  `W` lies in the span of the vectors `π u w - w` with `w ∈ W` and `u` in the lifted radical
  `kpTwoBlockRadicalOfShape σ D hn h`. That is, the coinvariants of `W` along these radicals
  vanish. This is the argument of `kpWhittakerCuspidalPiece` (module `KPWhittakerCuspidalPieceProof`)
  for a representation of the mirabolic preimage alone. It uses `MirabolicRank.exists_translatesInCuts`, and
  the passage from the cuts of the mirabolic cover to the lifted radicals uses two auxiliary lemmas
  of `KPWhittakerCuspidalPieceProof` (opened with `open private`).
* `kpFinitePlaceAdelicEmbedding_mem_kpPlacesMirabolicPreimage`: `j_v` sends
  `kpMirabolicPreimage σ_v` into `kpPlacesMirabolicPreimage D S` for every finite set `S` of places.
  The coordinate of `j_v g` at `v` is the projection of `g`; the other coordinates are `1`.
* `kpPlacesWhittakerKernel … S ψ hψc hψK T hTc hTs` (a definition): the subspace of the vectors
  `x ∈ V` such that `borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
  ψ (T x)` vanishes on `kpPlacesMirabolicPreimage D S`. It is a subspace because the Whittaker
  coefficient is additive and homogeneous on continuous `σ`-invariant functions (the module
  `BorelWhittakerSpan`, with the splitting of the adelic upper unipotent group of the module
  `GenuineBorelUnipotentSplitting`). `mem_kpPlacesWhittakerKernel` unfolds membership.
* `kpPlacesWhittakerKernel_stable`: the subspace is stable under `π`, because
  `kpPlacesMirabolicPreimage D S` is a subgroup containing `j_v (P̃_v)` and the Whittaker
  coefficient commutes with right translation.
* `whittakerForm_eq_zero_of_mem_kpPlacesWhittakerKernel`: the main theorem described at the top,
  with the hypotheses that `S` contains `v` (as `.inl v`), that `π` is smooth for the topology of
  the local splitting data `Dv`, and that `ℓ` is a Whittaker form for `kpMirabolicCover σ_v Dv`
  with `LinearMap.ker T ≤ LinearMap.ker ℓ`.
* `kpWhittakerFunctional_eq_zero_of_mem_kpPlacesWhittakerKernel`: the same for a smooth
  representation `ρ_v` of the whole local cover at `v`, restricted to `P̃_v`, and a functional `ℓ`
  in `kpWhittakerFunctionals σ_v Dv hn ψ_v ρ_v` (through `kpMirabolicCover_isWhittakerForm`).

## Proof of the main theorem

Write `K_S` for `kpPlacesWhittakerKernel` and suppose `ℓ x ≠ 0` for some `x ∈ K_S`.

1. `K_S` is a subrepresentation of `π`, hence smooth (`isSmooth_subrepresentation`), and the
   restriction of `ℓ` to `K_S` is a nonzero Whittaker form of it.
2. `exists_whittakerForm_ne_zero_cuspidal_span` applied to `K_S` gives `x' ∈ K_S` with
   `ℓ x' ≠ 0` whose `P̃_v`-span `W ⊆ K_S` has vanishing coinvariants along every lifted two-block
   radical.
3. `CompatibleBorelLift.eq_zero_of_cuspidalPiece` is applied with `H = kpPlacesMirabolicPreimage D S`,
   the group `P̃_v`, the homomorphism `j_v` restricted to `P̃_v`, the map `T` restricted to `K_S`,
   and the lift built from the splitting of the adelic upper unipotent group. Its hypotheses hold
   for the following reasons.
   * `H` contains the lifted adelic upper unitriangular group and the lifts of the rational
     mirabolic matrices (`mem_kpPlacesMirabolicPreimage_of_mem_upperUnipotent`,
     `mem_kpPlacesMirabolicPreimage_of_isMir`).
   * `j_v` sends the lifted radicals of `P̃_v` into the adelic lifted radicals
     (`exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U`).
   * Every `e ∈ H` lies in the mirabolic preimage at `v`. So it is `y * j_v g` with `g ∈ P̃_v` and
     `y` trivial at `v`, hence commuting with `j_v` (`exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage`,
     `mul_localEmbedding_comm_of_placeCoordinate_eq_one`).
   * The Whittaker coefficients of all `T y`, `y ∈ K_S`, vanish on `H` by the definition of `K_S`.

   Hence `T x'` vanishes on `H`, in particular on the elements whose coordinates at all places of
   `S` are `1`.
4. `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset` (module
   `AdelicSemilocalVanishing`) gives `T x' = 0`, so `ℓ x' = 0` because `ℓ` vanishes on the kernel
   of `T`. This contradicts step 2.
