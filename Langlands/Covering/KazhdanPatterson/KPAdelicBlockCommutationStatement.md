# Block commutation on the number field Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationStatement` states that
the adelic Kazhdan–Patterson cover of `GL_r` over a number field satisfies Takeda's block
commutation `HasPowerBlockCommutation` of `Langlands.Covering.GlobalMetaplecticTensorProductStatements`
for every ordered block shape. This is the hypothesis under which that module states Takeda's
surjection (3.10), the left invariance of `σ` under the rational Levi, and the inclusion (3.13)
of `Π` in the automorphic forms. The statements are `Prop`-valued definitions; this file proves
none of them.

All declarations are in the namespace `Langlands.KazhdanPatterson`.

## The covers

`K` is a number field, `n` a positive natural number (`[NeZero n]`) and
`hζ : (primitiveRoots n K).Nonempty`, so that `K` contains the `n`-th roots of unity. The data
`r`, `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs` are those of `Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover`:
at each place `v`, centrality `hc v` of the kernel of the Steinberg group of type `A_r` over the
completion `K_v`, a homomorphism `ρ v` from that kernel to `μ_n(K)`, a subgroup `J v` of
`SL_{r+1}(K_v)` equal to the integral group at the places of `kpNumberFieldTamePlaces n`, and a
homomorphic lift `s v` of `J v` to the pushout extension with `hs`. From them,
`kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the restricted-product cocycle built from
the arithmetic Hilbert symbol `kpNumberFieldPlacePairing hζ`, and
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` the one built from the
Hilbert symbol of Kazhdan and Patterson, `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ`, the
inverse of the arithmetic one. `kpNumberFieldAdelicProjection D` of
`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL` is the projection of the extension
of `D` onto `AdelicGL K r`.

## The statements

- `KPArithmeticAdelicBlockCommutation`: for all such data with
  `ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹` for every place
  `v`, root `α` and units `a`, `b` of `K_v`, every topology on the extension of
  `D = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and every ordered block shape `B` of `r`,
  `HasPowerBlockCommutation (kpNumberFieldAdelicProjection D) B n` holds: for distinct blocks
  `i ≠ j`, every element of `GL̃^{(n)}_{r_i}(𝔸)` (the preimage of block `i` whose determinant is
  the `n`-th power of an idele) commutes with every element of the block cover `GL̃_{r_j}(𝔸)`.
- `WeilHilbertSymbol.KPAdelicBlockCommutation`: the same for the cover
  `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, with the premise
  `ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹`.
- `KPAdelicBlockCommutationStatement` is the conjunction of the two, at the universe level `u`
  of the number field.

## The hypotheses

The premise on `ρ` is the premise `hcoeff` of `kpNumberFieldAdelicRationalLift` and of
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: the local kernel maps send the Steinberg
torus defects to the inverse of the symbol used in the determinant correction. Without it `ρ` is
an arbitrary homomorphism from the local Steinberg kernel, and the construction is not identified
with the cover of Kazhdan and Patterson. It is also the hypothesis of the theorem
`steinbergKPCocycle_diagonal` of `Langlands.Covering.KazhdanPatterson.SteinbergPushout`, by which
the local cocycle is the Kazhdan–Patterson torus pairing `torusPairing H c` of the symbol `H` on
diagonal matrices. The injectivity of the rational torus-quotient projection, the other premise
of the rational lift, is not needed, since the statement does not involve the rational points.

`HasPowerBlockCommutation` is defined for a topological group, but it is a property of the group
structure alone. The topology `RestrictedProductCocycleData.adelicTopology` of the adelic cover
depends on topological inputs on the local covers that are not part of the data above, so the
statement quantifies over every topology on the extension; it applies in particular to that one.

## The expected proof

Let `x ∈ GL̃^{(n)}_{r_i}(𝔸)` and `y ∈ GL̃_{r_j}(𝔸)` with `i ≠ j`. Their images `g` and `h` are
block-diagonal matrices supported on distinct blocks, so they commute, and the commutator of `x`
and `y` is a coefficient in `μ_n(K)`. The cocycle of the adelic cover is the product over the
places of local cocycles (Kazhdan and Patterson, §0.2), so this coefficient is the product over
the places of the commutators of lifts of `g_v` and `h_v` in the local extensions, almost all of
which are trivial.

At a place `v`, the local cocycle (`adelicKPCocycleData` of
`Langlands.Covering.KazhdanPatterson.AdelicKPPullback`) is `kpPullbackCocycle` of the Steinberg
pushout cocycle normalized on the level `J v` by the coboundary of the lift `s v`, with the symbol
`H_v` and the parameter `c`. A coboundary does not change the commutator of lifts of commuting
elements. Without the normalization, `steinbergKPCocycle_equiv` identifies the extension with that
of `steinbergKPCocycle` over the identity maps, and `steinbergKPCocycle_diagonal`, with the
premise on `ρ`, gives the Kazhdan–Patterson torus pairing `torusPairing H_v c` on diagonal
matrices. The symbol is skew symmetric and `μ_n(K)` is killed by `n`, which is nonzero in `K_v`.
By
`ambientCrossBlockCommutator` of `Langlands.Covering.KazhdanPatterson.CrossBlockCommutator`
(Banks, Levy and Sepanski, §3, Theorem 11), the local commutator is a power of
`H_v(det g_v, det h_v)`. Since `det g = a^n` for an idele `a`, `det g_v = a_v^n` and
`H_v(a_v^n, det h_v) = H_v(a_v, det h_v)^n = 1`, so every local commutator, and hence the global
one, is trivial. The argument is the same for both symbols.

Takeda proves the pointwise commutation of `GL̃^{(n)}_{r_i}` and `GL̃^{(n)}_{r_j}`, locally and
globally, from the block compatibility of the cocycle (Takeda 2016, Lemma 3.1). The statement
here is the commutation of `GL̃^{(n)}_{r_i}(𝔸)` with the whole block cover `GL̃_{r_j}(𝔸)`, which
includes the lifted rational points of block `j`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1,
  pp. 38–44 (PDF pp. 5–11), for the local covers, their Hilbert symbol and the determinant
  correction, and §0.2, pp. 49–51 (PDF pp. 16–18), for the adelic cover as a quotient of the
  restricted product of the local covers. Registered source
  `kazhdan-patterson-1984-metaplectic-forms`.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- W. D. Banks, J. Levy and M. R. Sepanski, “Block-compatible metaplectic cocycles,” J. reine
  angew. Math. 507 (1999), 131–163, §3, Theorem 11, pp. 156–158 (PDF pp. 26–28): the commutator
  of lifts of elements of distinct blocks. Registered source
  `banks-levy-sepanski-1999-block-compatible`.
  [DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
- S. Takeda, “Metaplectic tensor products for automorphic representations of GL̃(r),” Canad. J.
  Math. 68 (2016), 179–240, Lemma 3.1, p. 194 (PDF p. 16). Registered source
  `takeda-2016-metaplectic-tensor-products-automorphic-gl` (printed page = PDF page + 178).

## Provenance

Derived. The property is the commutation Takeda uses for the Kazhdan–Patterson covers in the
global construction of the metaplectic tensor product, stated for the adelic cover of
`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover` with the general commutation
predicate of `Langlands.Covering.GlobalMetaplecticTensorProductStatements`.
