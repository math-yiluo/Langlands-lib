# The isomorphism `Ȳ_{+,tor} → H¹(u → W)` for tori: definitions

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §4 introduction and §4.1 (printed pp. 577–579: (4.1), Fact 4.1, the map (4.2)),
§4.3 (p. 581, the unbalanced cup product and its degenerate case), §4.6 (pp. 585–587,
Theorem 4.8). The author's errata (`kaletha-errata-addenda-2024`, §3, SHA-256
`4ab0b4d4ab22871bf59c16fe16ba5698a5ef57165a5158098f024c3f065f08b7`) give the explicit formula
`φ(γ) = ∏_{a ∈ Γ_{E/F}} (n a λ̄)(γ(a))` for the homomorphism attached to `λ̄`, which is the
formula behind `CorrespondsAt`.

## Group structure

For a commutative Galois group `G`, `rigidMul`, `rigidInv` and `rigidOne` are the pointwise
operations on rigid cocycles; the restriction to `u` of a product is the product of the
restrictions, which is algebraic because two levels have a common refinement (`Level.sup`,
`IsAlgebraicHom.mul`). `RigidH1.instCommGroup` is the induced abelian group structure on
`H¹(u → W, Z → G)`, the structure in which Theorem 4.8 is an isomorphism of abelian groups.

## Lattices (§4.1)

For a homomorphism `q : S → S̄` of commutative group schemes over `F`:

- `Ylat F K S` is `Y = X_*(S)`, the cocharacter lattice of `S_K` with the Galois action
  `LocalDuality.torusAction`; `latticeMap f` is the map of cocharacter lattices induced by `f`.
- `augmentationImage q` is `I Y ⊆ Ȳ`: the span of `σ y − y` for `y` in the image of `Y` under
  `q`, i.e. `I` applied to `Y ⊆ Ȳ` as in Kaletha (`Ȳ_+ = Ȳ / I Y`).
- `YbarPlus q` is `Ȳ_+ = X_*(S̄)/I Y` and `YbarPlusTor q` its torsion subgroup `Ȳ_{+,tor}`.
  Kaletha's Fact 4.1 identifies `Ȳ_{+,tor}` with `Ȳ^N/IY` for any splitting field; this is
  `YbarPlusTorNormStatement` in `Langlands.Endoscopy.Rigid.TateNakayamaStatement`.

## The map (4.2) to `Hom(u, Z)^Γ`

- `cocharacterEval λ x` is `λ(x) ∈ S(K)`, computed by the Library's evaluation
  `TorusPointsTensorGalois.coefficientEvaluation` of `x ⊗ λ`.
- `levelDelta i x` is `δ_e(x) ∈ u_{E/F,n}(K)`, the class of the map `Γ_{E/F} → μ_n(K)`
  supported at the identity with value `x` (after (3.3)).
- `CorrespondsAt q i ȳ φ` says that `φ : u → S(K)` is the image of `ȳ` under (4.2) computed at
  the level `i = (E/F, n)`: `E` splits `S̄` (`Gal(K/E)` acts trivially on `Ȳ`), `N_{E/F} ȳ = 0`,
  `nȳ = q_*(λ)` for some `λ ∈ Y`, and `φ = ψ ∘ (u → u_{E/F,n})` with `ψ(δ_e(x)) = λ(x)` for
  `x ∈ μ_n(K)`. Kaletha defines (4.2) as the composite of `Ȳ_{+,tor} → [Ȳ/Y]^N`, the
  isomorphism (4.1) `Ȳ/Y → Hom(μ_n, Z)`, `λ̄ ↦ (x ↦ x^{nλ̄})`, and the inverse of (3.3)
  `ψ ↦ ψ ∘ δ_e`. A Galois-equivariant `ψ` is determined by `ψ ∘ δ_e`, so the relation pins
  down `φ`; the compatibility of the levels is part of the source's construction.

## Tate–Nakayama (§4.3, Theorem 4.8)

- `IsFundamentalCocycle inv i c`: `c : Γ_{E/F} × Γ_{E/F} → E^×` (values fixed by `Gal(K/E)`)
  whose inflation to `Γ` is a `2`-cocycle of invariant `1/[E : F]`, i.e. a representative of
  the fundamental (canonical) class of `E/F`. Kaletha's `c_k`, built from the Weil group
  `W_{E_k/F}`, represents this class (§4.4).
- `tateNakayamaCochain i c λ` is `(c ∪ λ)(σ) = ∏_{a ∈ Γ_{E/F}} (σ a λ)(c(σ, a))`, the degenerate
  case `Δ = Θ` of the unbalanced cup product of §4.3 (Neukirch–Schmidt–Wingberg
  Proposition 1.4.7). For `E` splitting `S` the Galois action on `λ` factors through `Γ_{E/F}`,
  and the representative `Quotient.out a` of `a` does not matter. Tate's theorem says that
  `λ ↦ c ∪ λ` is the Tate–Nakayama isomorphism `X_*(S)_{Γ,tor} → H¹(Γ, S)` used by Kaletha.

## Kaletha's family

- `TorusObject F` packages `Z`, `S`, `S̄`, `z : Z → S` and `q : S → S̄`;
  `TorusObject.IsValid X K` says that this is an object `[Z → S]` of Kaletha's category `𝒯`
  with `S̄ = S/Z`: `S` and `S̄` are tori, `z` is a monomorphism with finite source, and `q` is
  surjective on `K`-points with kernel `Z(K)`.
- `TorusFamily W` is a family of bijections `Ȳ_{+,tor}(Z → S) ≃ H¹(u → W, Z → S)` indexed by
  the objects of `𝒯`.
- `IsKalethaTorusFamily inv W ι` lists the properties of Theorem 4.8: additivity; naturality
  for morphisms of `𝒯` (stated on representatives `ȳ` of classes); agreement with the
  Tate–Nakayama isomorphism `λ ↦ c ∪ λ` when `Z(K)` is trivial, for every level splitting `S`
  and every fundamental cocycle; and the lifting property, that for every representative `ȳ`
  and every admissible level the restriction to `u` of every cocycle representing `ι(ȳ)`
  corresponds to `ȳ`. §4.2 shows that the last two properties together with naturality
  determine `ι`.

The fundamental class and the canonical class `ξ` are both normalized with the same invariant
`inv`, as in the source, where `ξ` is chosen to be `-1` precisely so that `ι` agrees with the
Tate–Nakayama isomorphism rather than its negative (§3.1, after Theorem 3.1).
