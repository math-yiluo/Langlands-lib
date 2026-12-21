# Basic properties of `H¹(u → W, Z → G)`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §3.3, printed
pp. 573–577: the inflation–restriction sequence (3.5), Lemma 3.3, Lemma 3.4,
Propositions 3.5 and 3.6. For Proposition 3.6 the author's errata
(`kaletha-errata-addenda-2024`, §3, SHA-256
`4ab0b4d4ab22871bf59c16fe16ba5698a5ef57165a5158098f024c3f065f08b7`) give a direct proof of the
surjectivity of `a` for arbitrary affine algebraic groups, which the published proof covers
only for abelian or connected `G`. Definitions are in `Langlands.Endoscopy.Rigid.Cohomology`.
This file states the results and does not prove them.

## The sequence (3.5) and Lemma 3.3

Kaletha's exact sequence (3.5) is

`1 → H¹(Γ, G) → H¹(u → W, Z → G) → Hom(u, Z)^Γ → H²(Γ, G)`,

the last term only for abelian `G`. It holds for any extension of `Γ` by `u`.

- `InflationRestrictionStatement`: for any extension `W`, any Galois group `G` and any central
  Galois-stable `Z`, inflation is injective and its image is the set of classes with trivial
  restriction to `u`.
- `TransgressionStatement` (Lemma 3.3): for commutative `G`, `φ ∈ Hom(u, Z)^Γ` is a restriction
  exactly when `φ ∘ ξ_s` is a coboundary in `G`, where `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` for a
  continuous section `s` of `W → Γ`. The source identifies the last map of (3.5) with
  `φ ↦ φ(ξ)` followed by `H²(Γ, Z) → H²(Γ, G)`, up to sign; exactness concerns only its kernel,
  so the sign plays no role. The Galois action on `G` is assumed smooth (locally constant
  orbit maps), as for `K`-points of an algebraic group.

## Finiteness and split tori

- `RigidH1FiniteStatement` (Lemma 3.4): for a local field of characteristic `0`
  (`IsLocalInvariant`), any extension `W`, an affine group scheme `G` locally of finite type
  over `F` and a finite central monomorphism `Z → G`, `H¹(u → W, Z → G)` is finite. The source's
  proof uses the finiteness of `Hom(u, Z)^Γ` and of `H¹(Γ, G^z)` for twists of `G`
  (Platonov–Rapinchuk, Theorem 6.14), which holds for every extension.
- `SplitTorusVanishingStatement` (Proposition 3.5): for the canonical extension and a split
  torus `S` with a finite subgroup `Z`, the set `H¹(u → W, Z → S)` has at most one element (it is
  `{0}`). The canonical class is needed: the source uses the injectivity of
  `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` for split `Z` (Proposition 3.2).

## Proposition 3.6

`QuotientMapStatement`: for the canonical extension, an affine algebraic group `G`, a finite
central monomorphism `Z → G` and a homomorphism `q : G → Ḡ` that is surjective on `K`-points
with kernel exactly `Z(K)`, the map `a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` reaches every class with a
locally constant representative, and the classes mapping to the neutral class are exactly the
image of `H¹(u → W, Z → Z) → H¹(u → W, Z → G)` (the middle column of diagram (3.6)). For the
quotient `Ḡ = G/Z`, the hypotheses on `q` hold because `K` is separably closed of
characteristic `0`. The statement is made for every such `q`, which covers the quotient. The
other parts of the diagram are the sequence (3.5) and the long exact sequence of Galois
cohomology.
