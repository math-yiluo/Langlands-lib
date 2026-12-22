# Proof of the central character convention

The module `Langlands.Stabilization.Geometric.CentralCharacterConventionProof` proves
`CentralCharacterConventionStatement` (module `CentralCharacterConvention`) as the theorem
`centralCharacterConvention`.

## The statement

J. Arthur, *A stable trace formula III. Proof of the main theorems*, Annals of Math. 158 (2003),
§2, p. 16. Let `Z` be the common central induced torus of the global `K`-group `G` and `ζ` an
automorphic character of `Z(𝔸)` trivial on `Z(F)`. Suppose that for every place `v ∉ V` the local
character `ζ_v` is trivial on the bounded elements of `Z(F_v)` (`ζ.TrivialOnBoundedOutside V`).
Let `w ∈ Z(G)_{V,o}`, let `j` be a tuple of local components of `G_V`, and let `c ∈ Z_V` be such
that `w` acts on the component `j` of `G_V` through `c`, that is
`Q.atIndices V j w = Z.embedAt V j c`. Then `ζ_V(c) = ∏_{v ∈ V} ζ_v(c_v) = 1`
(`Q.TrivialOnTorusKernel Z V ζ`). Arthur uses this to see that the translate `f_z` of a test by
a representative `z` of a class in `Z(G)^-_{V,o}` does not depend on the representative.

## The proof

Arthur states the convention without proof. The Lean proof follows the reasoning behind it.

1. If `V` is empty the product is empty and equals one.
2. Otherwise the tuple `j` comes from a global component `i` (the surjectivity field `G.onto`),
   and `GlobalCentre.atIndices_indices` turns the hypothesis into
   `G.rationalAt V i s = Z.embedAt V (G.indices V i) c` with `s = Q.onPoints i w`, the image of
   `w` in `G_i(F)`.
3. The theorem `GlobalCentralTorus.rationalAt_lift` of the module `RationalTorusFibreProof` gives
   a rational point `z ∈ Z(F)` with image `s` in `G_i(F)` and with `Z.rationalAt V z = c`. So
   `c` is the image of the rational point `z` at the places of `V`.
4. `GlobalCentralTorus.toPlacePoints_rationalAt`: the local model of `z` at `v`, read in the
   completion `F_v`, is the `v`-coordinate of the diagonal adelic point `a` of `z`. Hence
   `ζ_V(c) = ∏_{v ∈ V} ζ_v(a_v)`.
5. `GlobalCentralTorus.atPlace_rational_mem_compact`: for every `v ∉ V`, the coordinate `a_v`
   lies in a compact subgroup of `Z(F_v)`. Since `w ∈ Z(G)_{V,o}`, the localization of `s` at `v`
   lies in a compact subgroup `K` of the local component (`GlobalCentre.boundedOutside_onPoints`).
   Its image under the continuous localization map is compact
   (`ComponentLocalization.continuous_toPlacePoints`) and contains the `v`-coordinate of the
   diagonal point of `s` (`ComponentLocalization.toPlacePoints_onPoints`). The map
   `Z(F_v) → G_i(F_v)` is a closed embedding because `Z → G_i` is a closed immersion
   (`GroupScheme.isClosedEmbedding_affinePointsTarget`). So the preimage of that compact subgroup
   is a compact subgroup of `Z(F_v)`. It contains `a_v` by the naturality
   `affinePointsTarget_atPlace_rational` of diagonal points.
6. `GlobalCentralTorus.Character.prod_atPlace_eq_one`: if `ζ(a) = 1` and every `a_v` with
   `v ∉ V` lies in a compact subgroup on which `ζ_v` is trivial, then
   `∏_{v ∈ V} ζ_v(a_v) = 1`. The truncations of `a` (equal to `a` at the places of a finite set
   and to `1` elsewhere) tend to `a` (`AdelicGroupPoints.tendsto_truncate`). By
   `Character.character_truncate`, `ζ` of a truncation is the product of the local characters
   over its finite set, and this product equals `∏_{v ∈ V} ζ_v(a_v)` once the set contains `V`.
   Continuity of `ζ` and `ζ(a) = 1` give the claim. Here `ζ(a) = 1` because `ζ` is trivial on
   `Z(F)` (`ζ.principal`).

## Declarations

- `GlobalCentralTorus.Character.character_truncate`: `ζ` of the truncation of an adelic point to
  a finite set `s` is `∏_{v ∈ s} ζ_v(a_v)`.
- `GlobalCentralTorus.Character.prod_atPlace_eq_one`: step 6.
- `GlobalCentralTorus.toPlacePoints_rationalAt`: step 4.
- `affinePointsTarget_atPlace_rational`: a homomorphism `f : H → K` of group schemes over `F`
  carries the `v`-coordinate of the diagonal adelic point of `x ∈ H(F)` to that of `f(x)`.
- `GlobalCentralTorus.atPlace_rational_mem_compact`: step 5.
- `centralCharacterConvention : CentralCharacterConventionStatement`.
