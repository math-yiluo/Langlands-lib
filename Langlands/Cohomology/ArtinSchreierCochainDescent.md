# Vanishing of `𝔽_p`-cochain cohomology by Artin–Schreier descent

`Langlands/Cohomology/ArtinSchreierCochainDescent.lean`, namespace `Langlands.HomogeneousCochain`.

An algebraic, cochain-level form of the argument showing that the `𝔽_p`-cohomology of the
fundamental group of a connected affine scheme of characteristic `p` vanishes in degrees `≥ 2`
(Katz 1986, Lemma (1.4.3), p. 79). For a field this is Serre, *Galois Cohomology*, II.2.2,
Proposition 3, p. 75: the Artin–Schreier sequence `0 → ℤ/p → k_s → k_s → 0`, `x ↦ x ^ p - x`,
and the vanishing of the higher cohomology of `k_s`. Katz (1986), (1.4.5)–(1.4.6), pp. 80–81,
deduces the lemma from the Artin–Schreier sequence on the étale site and the direct limit of the
Hochschild–Serre spectral sequences of the finite connected Galois covers. The file replaces
both steps by explicit
operations on homogeneous cochains (`Langlands/Cohomology/HomogeneousCochainFunctions.lean`)
at finite levels; it involves no topology and no schemes.

## Setting

A group `π`, a family of finite groups `G i` with surjective homomorphisms `q i : π →* G i`, and
commutative rings `B i` of characteristic `p` with an action `MulSemiringAction (G i) (B i)`;
`π` acts on `B i` through `q i` (`actionVia (q i) (B i)`). In the application `G i` runs over
the Galois groups of the connected finite étale Galois covers `Z' → Z`, `q i` is the quotient map
of the fundamental group and `B i = Γ(Z', 𝒪)`.

## Declarations

- `actionVia q R g`: the action of `g : π` on `R` through `q`, as an additive map;
  `actionVia_apply`.
- `cons_mul_cons`, `mul_cons`: componentwise products with `Fin.cons`.
- `cone_isEquivariant_isRightInvariant`: for a section `surjInv hq` of `q` and the coefficients
  `γ • t` (`γ : G`), the cone of an equivariant, right `ker q`-invariant cochain is again
  equivariant and right `ker q`-invariant (the sum over `G` is reindexed by `γ ↦ q g * γ`).
- `exists_d_eq_of_sum_smul_eq_one`: if `∑ γ, γ • t = 1`, every equivariant, right
  `ker q`-invariant cocycle of positive degree with values in `R` is the differential of an
  equivariant, right `ker q`-invariant cochain. This is the vanishing of `H^n(G, R)`, `n ≥ 1`,
  for a ring with an element of trace `1`, the cochain form of the classical proof that the
  higher additive Galois cohomology of a Galois extension vanishes.
- `finite_range_of_isRightInvariant`: a right `ker q`-invariant cochain factors through
  `G^m` and so has finitely many values.
- `artinSchreier R p : R →+ R`, `b ↦ b ^ p - b`, with `artinSchreier_apply`,
  `artinSchreier_castHom` (it kills the image of `ZMod p`), `map_artinSchreier` (it commutes
  with ring homomorphisms) and `smul_artinSchreier` (with ring actions).
- `smul_castHom`: a ring action fixes the image of `ZMod p`.
- `d_ringHom_comp`: a ring homomorphism commutes with `d`.
- `exists_roots_finset`: if every element `b` of every level `B i` becomes of the form
  `r ^ p - r` under an equivariant ring homomorphism `B i →+* B j` to a level with
  `ker q j ≤ ker q i`, then so does every finite set of elements, simultaneously.
- `exists_d_eq_of_artinSchreier` (the main theorem): assume that each `B i` has an element `t`
  with `∑ γ, γ • t = 1`, that every `b : B i` with `b ^ p = b` lies in the image of `ZMod p`, and
  the hypothesis of `exists_roots_finset`. Then every `π`-invariant cocycle
  `F : (Fin (n + 3) → π) → ZMod p` (degree `n + 2 ≥ 2`) which is right invariant under some
  `ker q i` is the differential of a `π`-invariant cochain which is right invariant under some
  `ker q j`.

## Proof of the main theorem

Write `ι` for the inclusion of `ZMod p` in a level and `℘ = artinSchreier`.

1. `ι ∘ F` is an equivariant cocycle with values in `B i`; by
   `exists_d_eq_of_sum_smul_eq_one` it is `d E₁` with `E₁` equivariant and right
   `ker q i`-invariant.
2. `℘ ∘ E₁` is a cocycle, since `d (℘ ∘ E₁) = ℘ ∘ ι ∘ F = 0`; so it is `d D` with `D`
   equivariant and right `ker q i`-invariant.
3. `D` has finitely many values (`finite_range_of_isRightInvariant`); by `exists_roots_finset`
   there are a level `j`, an equivariant `f : B i →+* B j` and `ρ : B i → B j` with
   `℘ (ρ b) = f b` for these values.
4. `D' x = q j (x 0) • ρ (D (x 0⁻¹ * x))` is equivariant, right `ker q j`-invariant (using the
   equivariance and right invariance of `D` and `ker q j ≤ ker q i`), and `℘ ∘ D' = f ∘ D`.
5. `E₂ = f ∘ E₁ - d D'` satisfies `d E₂ = f ∘ ι ∘ F = ι ∘ F` and
   `℘ ∘ E₂ = f ∘ ℘ ∘ E₁ - d (f ∘ D) = 0`, so its values are fixed by Frobenius and lie in the
   image of `ZMod p`: `E₂ = ι ∘ E`. Injectivity of `ι` (`ZMod.castHom_injective`) shows that
   `E` is invariant, right `ker q j`-invariant and `d E = F`.
