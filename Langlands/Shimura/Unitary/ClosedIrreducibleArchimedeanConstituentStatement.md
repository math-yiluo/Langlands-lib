# Uniqueness of the archimedean constituent of a closed irreducible summand of `L²(G₀)`

Module `Langlands.Shimura.Unitary.ClosedIrreducibleArchimedeanConstituentStatement`, namespace
`Langlands.Shimura.CentralSimpleUnitaryData`.

## Setting

`D : CentralSimpleUnitaryData E K A m` is a central simple unitary datum over a CM extension
`K / E` (with `E` totally real), and `C : HarrisSignatureCharts D.toSecondKindInvolution m Φ`
is a family of Harris signature charts for it. `G₀ = D.rationalUnitaryGroupScheme` is the
unitary group over `ℚ`. Through the charts of `C`, its real points are modelled by the unitary
group `σ.unitary = U(m - 1, 1) × ∏_{τ ≠ d} U(m)` of
`σ = harrisArchimedeanInvolution m (E →+* ℝ) C.distinguished`, and `σ.unitary` maps into
`G₀(𝔸)` at the archimedean place by `D.unitaryArchimedeanAdelic C`. The pair
`(𝔤, K₀,∞) = harrisUnitaryPair m (E →+* ℝ) C.distinguished` consists of
`𝔤 = ∏_{τ} 𝔤𝔩_m(ℂ)` (`HarrisUnitaryLieAlgebra m (E →+* ℝ)`) and the maximal compact subgroup
`K₀,∞ = harrisUnitaryK m (E →+* ℝ) C.distinguished = U(m - 1) × U(1) × ∏_{τ ≠ d} U(m)` of
`σ.unitary`. All these objects are defined in the Library module
`Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`.

## Statement

`D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C` is the following proposition.

For every proof `hCST` of the Library hypothesis `CentralSplitTorusCharacterStatement` and every
proof `hG₀` that `G₀` is connected reductive, let `[G₀] = (A_{G₀} G₀(ℚ))\G₀(𝔸)`
(`Langlands.Global.RestrictionSplitCentre.CanonicalQuotient ℚ G₀`, a left coset space), where
`A_{G₀}` is the image in `G₀(𝔸)` of the positive real points of the chosen split component of
`G₀`, and let `R = canonicalL2RightAction ℚ G₀ hCST hG₀` be the action of `G₀(𝔸)` by right
translation on `L²([G₀])` for the canonical measure `canonicalMeasure ℚ G₀`. Let `T₀` be a
subrepresentation of `R` that is closed and irreducible (`IsClosedIrreducible T₀`: `T₀ ≠ 0`,
`T₀` is closed, and every closed subrepresentation contained in `T₀` is `0` or `T₀`).

Let `V` and `V'` be complex vector spaces (in `Type`), with representations `ρ` of `K₀,∞` on `V`
and `π : 𝔤 → End(V)` of `𝔤` (a morphism of complex Lie algebras), and likewise `ρ'`, `π'` on `V'`,
and let `emb : V → L²([G₀])` and `emb' : V' → L²([G₀])` be `ℂ`-linear maps. Suppose that

* `(ρ, π)` and `(ρ', π')` are `(𝔤, K₀,∞)`-modules (`HarishChandraPair.IsGKModule`: every vector
  is `K₀,∞`-finite, matrix coefficients are continuous on `K₀,∞` and differentiable along
  tangent curves in `K₀,∞` with derivative given by `π`, and `ρ(k) π(X) = π(Ad(k) X) ρ(k)`);
* both are irreducible (`Langlands.Archimedean.IsIrreducibleGKModule`: the space is nonzero and
  has no subspace other than `0` and itself stable under both the group and the Lie algebra);
* both occur in `T₀` at the archimedean place through `emb` and `emb'`
  (`D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀`): `emb` is injective with image in `T₀`,
  `emb(ρ(k) v) = R(k) emb(v)` for `k ∈ K₀,∞` (acting through `D.unitaryArchimedeanAdelic C`),
  and for every curve `c` in `σ.unitary` with `c(0) = 1` whose matrix entries have derivative
  the entries of `X ∈ 𝔤` at `0` (`IsHarrisUnitaryTangent c X`) and every `v ∈ V`, the curve
  `t ↦ R(c(t)) emb(v)` in `L²([G₀])` has derivative `emb(π(X) v)` at `t = 0`; and likewise for
  `emb'`.

Then there is a `ℂ`-linear isomorphism `e : V ≃ V'` with `e(ρ(k) v) = ρ'(k) e(v)` for all
`k ∈ K₀,∞` and `e(π(X) v) = π'(X) e(v)` for all `X ∈ 𝔤`.

No admissibility, unitarity or continuity hypothesis is put on `V` or `V'`, and no topology is
put on them.

## Origin

For a closed irreducible summand `T₀ = T₀,∞ ⊗ T₀,f` of the discrete spectrum of `G₀`, the
`(𝔤, K₀,∞)`-module of the archimedean component `T₀,∞` is the only irreducible
`(𝔤, K₀,∞)`-module occurring in `T₀`. Clozel works with the archimedean component of the
summand `T₀` obtained by descent (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991): Proposition 4.11, printed
pp. 129–130, and §5.2, the real-place discussion "Considérons maintenant la place réelle"
leading to (5.18) on pp. 138–139, and Corollaire 5.6 on p. 142). The
proposition is the form of this uniqueness that the Library's predicate
`IsUnitaryArchimedeanEmbedding` needs: the descent (`ClozelUnitaryDescentStatement`, clause (ii))
supplies one cohomological irreducible `(𝔤, K₀,∞)`-module occurring in `T₀`, and an argument
that produces another one by restriction from the similitude group needs the two to agree.

## Why it holds

This is a derived statement; the following argument shows it is true. Identify `G₀(ℝ)` with
`σ.unitary` through the charts, so that `G₀(𝔸) = G₀(ℝ) × G₀(𝔸_f)` and `T₀` is an irreducible
unitary representation of this product. The group `G₀(ℝ)` is a connected linear real reductive
group, hence of type I (Harish-Chandra), so `T₀ ≅ σ ⊗̂ H` as a representation of `G₀(ℝ)`, where
`σ` is an irreducible unitary representation of `G₀(ℝ)` and `G₀(ℝ)` acts trivially on the Hilbert
space `H` (the tensor product theorem for irreducible unitary representations of a product with
one factor of type I; Dixmier, *C\*-algebras*, §13.1).

By Harish-Chandra's admissibility theorem, every `K₀,∞`-isotypic component `σ[δ]` is
finite-dimensional and consists of smooth vectors, and the `(𝔤, K₀,∞)`-module `σ_K` of
`K₀,∞`-finite vectors is irreducible. A `K₀,∞`-finite vector of `T₀` lies in a finite sum of
isotypic components `σ[δ] ⊗̂ H = σ[δ] ⊗ H`, so `emb(V) ⊆ σ_K ⊗ H` (algebraic tensor product).
For `w = Σ eᵢ ⊗ hᵢ` in this space and a one-parameter subgroup `c(t) = exp(tX)`, `X` in the real
Lie algebra, `R(c(t)) w = Σ σ(c(t)) eᵢ ⊗ hᵢ` has derivative `Σ dσ(X) eᵢ ⊗ hᵢ` at `0`; comparing
with the derivative condition of `IsUnitaryArchimedeanEmbedding` and extending `ℂ`-linearly
gives `emb(π(X) v) = (dσ(X) ⊗ 1) emb(v)` for all `X ∈ 𝔤`. Hence `emb` is an injective map of
`(𝔤, K₀,∞)`-modules from `V` into `σ_K ⊗ H`, which is a direct sum of copies of the simple module
`σ_K` (one for each vector of a basis of `H`). A simple submodule of such a sum is isomorphic to
`σ_K`, so `V ≅ σ_K`; in the same way `V' ≅ σ_K`, and therefore `V ≅ V'`.

The module states the proposition and does not prove it.
