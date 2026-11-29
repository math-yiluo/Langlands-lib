# The Steinberg identity for the arithmetic Hilbert symbol

The module `Langlands.KTheory.HilbertNormResidueSteinbergStatement` defines
the proposition `Langlands.KTheory.HilbertNormResidueSteinbergStatement.{u}`.
It states the target and contains no proof.

## Statement

For every field `F : Type u` in an arbitrary universe `u`, with
`[ValuativeRel F]`, `[TopologicalSpace F]` and
`[IsNonarchimedeanLocalField F]`, every positive `n` (given as
`[NeZero n]`), every `hζ : (primitiveRoots n F).Nonempty` and all units
`a b : Fˣ`,

```text
(a : F) + (b : F) = 1  →  hilbertNormResidue hζ a b = 1
```

in `rootsOfUnity n F`. Here `hilbertNormResidue`, from
`Langlands.KTheory.HilbertNormResidue`, is the Library's arithmetic Hilbert
norm-residue symbol: `hilbertNormResidue hζ a b` evaluates the Kummer
character of `b` on `KummerNorm.radicalField F n (b : F)` at
`arithmeticFiniteArtin F R a`, so its image in that field is
`σ_a(β) / β` for any `β` with `β ^ n = b`, where `σ_a` is the arithmetic
Artin automorphism of `a` (`algebraMap_hilbertNormResidue_radicalField`).
The proposition therefore says that `σ_a` fixes the `n`-th roots of `b`
whenever `a + b = 1`.

The hypothesis is the Steinberg relation in the form used by the field
`steinberg'` of `Langlands.KTheory.SteinbergSymbol`
(`Langlands.KTheory.MilnorK2`). Since `a` and `b` are units, `a + b = 1`
means exactly that `b ≠ 0, 1` and `a = 1 - b`. No further condition is
imposed: the statement includes `n = 1`, equal and mixed characteristic,
the residue characteristic dividing `n`, and the case where `b` is already
an `n`-th power in `F`. The existence of a primitive `n`-th root of unity
forces `n` to be prime to the characteristic of `F`.

## Source

John Milnor, *Introduction to Algebraic K-Theory* (1971), §15,
Remark 15.10, printed p. 152 (PDF p. 154), source ID
`milnor-1971-introduction-algebraic-k-theory`, retained file SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
There the norm-residue pairing `F* × F* → μ_n` is adjoint to the composite
of the local reciprocity map `F* → G = Gal(K/F)` with the Kummer
isomorphism `G ≅ Hom(F*, μ_n)`, `σ ↦ (β ↦ σ(ⁿ√β)/ⁿ√β)`; so the pairing of
`(α, β)` is `σ_α(ⁿ√β)/ⁿ√β`. Milnor states the Steinberg identity
`(1 - β, β) = 1`, noting that `1 - β` is a norm from `F(ⁿ√β)`. With
`a = 1 - b`, the displayed proposition is that identity with the same order
of arguments as `hilbertNormResidue`.

Milnor does not fix the sign of the reciprocity map in this remark. The
Library's symbol uses the arithmetic normalization of `arithmeticFiniteArtin`;
the geometric map is its inverse, so the identity holds in one normalization
exactly when it holds in the other.
