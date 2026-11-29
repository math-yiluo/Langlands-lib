# The bimultiplicative arithmetic Hilbert pairing and its norm kernel

Let `F` be a nonarchimedean local field, let `n` be positive, and let
`hζ : (primitiveRoots n F).Nonempty`. The module
`Langlands.KTheory.HilbertNormResiduePairing` bundles the arithmetic Hilbert
symbol `hilbertNormResidue hζ a b` of
`Langlands.KTheory.HilbertNormResidue` into a pairing and identifies the
units `a` with trivial symbol against a fixed `b`.

## The pairing

`hilbertNormResiduePairing hζ : Fˣ →* Fˣ →* rootsOfUnity n F` sends `a` to the
homomorphism `b ↦ hilbertNormResidue hζ a b`. Its value on every pair of units
is the symbol itself, by `hilbertNormResiduePairing_apply` (which holds by
definition). The first argument is the one that goes into the arithmetic Artin
map, and the second is the radicand, as in the symbol.

The two homomorphism conditions are the theorems below.

- `hilbertNormResidue_mul_left`: `(a * a', b) = (a, b) (a', b)`. The symbol is
  the Kummer character of `b` evaluated at `arithmeticFiniteArtin F R a`, with
  `R = KummerNorm.radicalField F n (b : F)`. Both maps are homomorphisms, so the
  equation follows by unfolding the definition and applying `map_mul`.
- `hilbertNormResidue_mul_right`: `(a, b * c) = (a, b) (a, c)`. Let `M` be the
  compositum `radicalField F n b ⊔ radicalField F n c` in
  `AlgebraicClosure F`. It is finite and abelian over `F` by Mathlib's
  `IsAbelianGalois.sup`. The inclusions of the two radical fields give `β, γ`
  in `M` with `β ^ n = b` and `γ ^ n = c`, so `(β * γ) ^ n = b * c`. With
  `σ = arithmeticFiniteArtin F M a`, the theorem `algebraMap_hilbertNormResidue`
  evaluates the three symbols in `M` as `σ(β γ)/(β γ)`, `σ β / β` and
  `σ γ / γ`. Since `σ` is multiplicative, the first is the product of the other
  two. The algebra map `F → M` is injective, which gives the equation in
  `rootsOfUnity n F`.

The simp lemmas `hilbertNormResidue_one_left` and
`hilbertNormResidue_one_right` are the values of the pairing at `1`.
`hilbertNormResidue_pow_right_self` gives `(a, c ^ n) = 1`. It applies
multiplicativity in the second argument and uses that the values are `n`-th
roots of unity.

## The norm kernel

`hilbertNormResidue_eq_one_iff_mem_normSubgroup` states that, for all units
`a` and `b`,

`hilbertNormResidue hζ a b = 1 ↔ a ∈ LocalClassField.normSubgroup F (radicalField F n (b : F))`.

Here `radicalField F n (b : F)` is the actual splitting field of
`X ^ n - C (b : F)` inside `AlgebraicClosure F`, for every unit `b`. This
includes reducible binomials and the case of degree one. The proof takes the
root `rootOfSplitsXPowSubC` of `b` in that field. The theorem
`hilbertNormResidue_eq_kummerCharacter` writes the symbol as the Kummer
character of this root at `arithmeticFiniteArtin F R a`. The character is
injective on `Gal(R/F)` by `kummerCharacter_injective`, so the symbol is `1`
exactly when the Artin automorphism is `1`. By
`arithmeticFiniteArtin_eq_one_iff` this means that `a` lies in the norm
subgroup.

`ker_hilbertNormResiduePairing_flip` states the same as an equality of
subgroups of `Fˣ`. The kernel of `(hilbertNormResiduePairing hζ).flip b`, the
map `a ↦ (a, b)`, is `normSubgroup F (radicalField F n (b : F))`.

In the degree-one case `b = c ^ n`, the symbol is trivial. The theorem
`normSubgroup_radicalField_pow_self_eq_top` concludes that every unit is a norm
from `radicalField F n ((c ^ n : Fˣ) : F)`.

## Source

John Milnor, *Introduction to Algebraic K-Theory* (1971), §15, Remark 15.10,
printed p. 152 (PDF p. 154). There the Kummer isomorphism
`G ≅ Hom(F*, μₙ)`, given by `σ ↦ (β ↦ σ(ⁿ√β)/ⁿ√β)`, is composed with the norm
residue isomorphism of local class field theory. The composite
`F* → Hom(F*, μₙ)` is adjoint to the bimultiplicative pairing
`F* × F* → μₙ`. The remark then compares the norm residue maps of the maximal
Kummer extension and of `E = F(ⁿ√β)` by restriction. This comparison shows that
the pairing with `β` is trivial on the norms from `E`, and the remark uses it
to prove the Steinberg identity `(1 - β, β) = 1`. Since `F` contains the `n`-th
roots of unity, `E` is the splitting field of `X ^ n - β`.

The module proves multiplicativity in the radicand in the compositum of two
radical fields rather than in the maximal Kummer extension. It proves the
converse, that trivial symbols come from norms, by the faithfulness of the
Kummer character on `Gal(E/F)`. The norm residue map is the arithmetic Artin
map, the normalization of `Langlands.KTheory.HilbertNormResidue`.

The source ID is `milnor-1971-introduction-algebraic-k-theory` and the
retained file has SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
