# The comparison of normalized transfer factors from Kottwitz's isomorphism and Proposition 3.2

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), 61–101,
cited from the author's arXiv version 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`), §4.2, the equality of transfer factors claimed and
proved on arXiv pp. 15–16, with Proposition 3.2 and Kottwitz's isomorphism (3.4) as inputs. The
module proves `IsocrystalFactorComparisonStatement` (of
`Langlands.Endoscopy.Rigid.IsocrystalFactorStatement`). It first derives it from
`KottwitzTorusStatement` and `TorusComparisonStatement` (of
`Langlands.Endoscopy.Rigid.IsocrystalTorusStatement`), taken as hypotheses
(`isocrystalFactorComparison_of`), and then applies this to the Library proofs of the two
statements (`isocrystalFactorComparison`). The cocycle part of the argument is in
`Langlands.Endoscopy.Rigid.IsocrystalFactorCocycle` and the lattice part in
`Langlands.Endoscopy.Rigid.IsocrystalFactorLattice`.

## `comparisonCocycle_incl_mem`

Let `f : W → 𝓔` be a push-out map, `[Z_S → S]` with `S` a commutative group scheme, `c` a class
in `H¹(u → W, Z_S → S)` and `z_S` a basic cocycle of `𝓔` in `S(K)`. If the image of `c` in
`H¹(u → W, S → S)` (`schemeMap` along the identity of `S`) is the image of `[z_S]` under the
comparison map (3.14) (`comparisonMap`), then `z_S(f(x)) ∈ Z_S(K)` for every `x ∈ u`.

Proof: represent `c` by a rigid cocycle `r`. The two images are represented by `r` and by
`w ↦ z_S(f(w))`, which are cohomologous: `z_S(f(w)) = a⁻¹ r(w) σ_w(a)` for some `a ∈ S(K)`. For
`w = x ∈ u` the Galois image of `w` is trivial, and `S(K)` is commutative, so
`z_S(f(x)) = r(x)`. A rigid cocycle in `H¹(u → W, Z_S → S)` takes values in `Z_S(K)` on `u`
(`restrictCocycle_mem`).

## `isocrystalFactorComparison_of`

`KottwitzTorusStatement → TorusComparisonStatement → IsocrystalFactorComparisonStatement`.

Proof. Take a value `v = a · b` of the rigid factor (5.10) with the data of `IsRigidFactorTerms`:
`δ`, `δ_K`, a stable conjugate `d` with `ψ(d.conj · δ_K · d.conj⁻¹) = δ'`, a torus object
`XS = [Z_S → S]` with `ζ_S : Z_S ≅ Z` and maximal torus `iS : S → G`, the maximal torus
`iH : S_H → H` with the admissible isomorphism `f_H : S_H → S`, `κ : S(K) → G(K)_δ`, the class
`c` with `κ_*(c) = inv(δ, δ')`, `j̄ : S̄ → H̄` and `ṡ_S` with `b = ⟨c, ṡ_S⟩`. The value of (4.1)
uses the same `a`, `b`, `δ`, `δ_K`, `S`, `iS`, `S_H`, `iH`, `f_H`, `δ_H` and `κ`, together with:

1. `g = d.conj`. The second condition of `IsIsocrystalFactorTerms` is `StableConjugate.conj_eq`
   combined with `d.point = δ'`.
2. `cS : C → S` with `cS ≫ iS = cG`. The centre is central
   (`IsSchemeTheoreticCenter.isCentral`), so `IsCentral.exists_factor_maximalTorus` applies.
3. `z_S` from `extendedTorusCocycle_exists`: `κ(z_S(e)) = g⁻¹ x_iso(e) σ_e(g)`. It also gives
   `z_S(x) = cS_*(λ)(x_{N'})` on `𝔻` for a cocharacter `λ` of `C` and a level `N'`. Finally, the
   image of `c` in `H¹(u → W, S → S)` is the image of `[z_S]` under the comparison map.
4. `jS = f_H⁻¹ ≫ iH`, a maximal torus by `IsMaximalTorus.iso_comp`, with `f_H ≫ jS = iH`, and a
   projection `p` for `jS` from `exists_isTorusProjection`.
5. `y ∈ X_*(S)` with `kappa_S(y) = [z_S]`. By `KottwitzTorusStatement` the family `kappa` is the
   unique family with the properties of `IsKottwitzTorusFamily`, and that family is surjective.

It remains to show `b = s(p(y))`. Choose a splitting level `N` of `S` (`exists_splitsAt`). The
Newton property (`IsKottwitzTorusFamily.newton`) gives `z_S(x) = N_{E/F}(y)(x_N)` on `𝔻`.
Comparing it with item 3, `exists_nsmul_eq_of_dPoints_eval` gives `k N_{E/F}(y) = m cS_*(λ)` with
`k ≠ 0`. On `u`, `N_{E/F}(y)(φ(x)_N) = z_S(f(x))` (`IsPushoutMap.incl`), which lies in `Z_S(K)`
by `comparisonCocycle_incl_mem`. So `exists_ybar` gives `ȳ` with
`[Γ : N] ȳ = q_*([Γ : N] y - N_{E/F}(y))`, and its class `yt` lies in `Ȳ_{+,tor}`
(`ybarPlus_mk_mem_torsion`). `TorusComparisonStatement` says that the images of `ι(yt)` and of
`kappa_S(y) = [z_S]` in `H¹(u → W, S → S)` agree. By item 3 the latter is the image of `c`. The
map along the identity of `S` is injective (`schemeMap_id_injective`), so `ι(yt) = c`. Hence
`b = ⟨c, ṡ_S⟩ = ṡ_S(yt) = ṡ(p̄(ȳ))`, where `p̄` is the projection for `j̄` given by
`IsTransportedRefinement`.

The relation (4.7) (`IsIsocrystalImage`) applies to `XT = XS`, `ζ_T = ζ_S ≪≫ ζ`, `iT = jS`, `j̄`,
`cT = cS`, `p`, `p̄`, `N`, `y`, `ȳ`, `μ = m λ` and `k`. Its hypotheses are:

* `XS.z ≫ jS = ζ_T.hom ≫ XH.z`: `IsCanonicalCenterEmbedding.comp_eq_iso` for the canonical
  embedding of `Z` in the refined endoscopic datum (`IsRefinedEndoscopicDatum.center`).
* `cS ≫ jS = cH`: `IsCanonicalCenterEmbedding.comp_eq` for `cG`, `cH`, using that `cH` is
  central.
* `q_S ≫ j̄ = jS ≫ q_H`: the condition `f_H ≫ q_S ≫ j̄ = iH ≫ q_H` of the rigid data, precomposed
  with `f_H⁻¹`.
* The validity of `XS`, the maximality of `jS`, the two projections, the splitting level, the
  relation `k N_{E/F}(y) = cS_*(m λ)` and the defining relation of `ȳ`, all shown above.

So `s(p(y)) = ṡ(p̄(ȳ)) = b`, and `v = a · b` is a value of (4.1).

The proof keeps the torus object `XS` of the rigid data. The injectivity of
`H¹(u → W, Z_S → S) → H¹(u → W, S → S)` used in step 4 of Kaletha's argument is
`schemeMap_id_injective` of `Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra`, applied to the
morphism `(𝟙 S, z_S) : [Z_S → S] → [S → S]`. The rigid cocycles for `Z_S → S` are among those
for `S → S`, and both sets are quotients by the same cohomology relation of cocycles of `W` in
`S(K)`.
`IsIsocrystalImage` holds for every pair of projections, so the uniqueness of the projections is
not needed.

## `isocrystalFactorComparison`

`IsocrystalFactorComparisonStatement`. It is `isocrystalFactorComparison_of` applied to
`kottwitzTorus : KottwitzTorusStatement` (`Langlands.Endoscopy.Rigid.KottwitzTorusProof`) and
`torusComparison : TorusComparisonStatement` (`Langlands.Endoscopy.Rigid.TorusComparisonProof`).
