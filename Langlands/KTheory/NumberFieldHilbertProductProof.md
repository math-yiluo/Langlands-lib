# Proof of Hilbert reciprocity over a number field

The module `Langlands.KTheory.NumberFieldHilbertProductProof` proves the proposition
`Langlands.KTheory.NumberFieldHilbertProductStatement.{u}` of the module
`Langlands.KTheory.NumberFieldHilbertProductStatement`, as the theorem

```lean
theorem Langlands.KTheory.numberFieldHilbertProduct :
    NumberFieldHilbertProductStatement.{u}
```

for an arbitrary universe `u`. The proof uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

## The statement proved

Let `K : Type u` be a number field and `n` a positive natural number (`[NeZero n]`), with
`hζ : (primitiveRoots n K).Nonempty`. For all units `a b : Kˣ`:

1. the function `v ↦ finiteHilbertSymbol hζ v a b` on `HeightOneSpectrum (𝓞 K)` has finite
   multiplicative support, and
2. `(∏ w : InfinitePlace K, infiniteHilbertSymbol hζ w a b) *
   (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteHilbertSymbol hζ v a b) = 1` in
   `rootsOfUnity n K`.

The local symbols are those of `Langlands.KTheory.NumberFieldHilbertSymbol`. No hypothesis
is added: the number field, its universe, the degree `n` and the units are arbitrary.

## Idea

Adjoin to `K` an `n`-th root `β` of `b`. Because `K` contains a primitive `n`-th root of
unity, the resulting extension `L` is finite and abelian over `K`, and the Kummer character
`χ(σ) = σ(β)/β` is a homomorphism from `Gal(L/K)` to `rootsOfUnity n K`. At every place,
the local Hilbert symbol of `a` and `b` equals `χ` evaluated at the inverse of the local
Artin factor of the principal idèle of `a` in `Gal(L/K)`. The global Artin product formula
says that the product of these local Artin factors is `1`. Since `χ` composed with
inversion is a homomorphism (the Galois group is commutative), the product of the local
Hilbert symbols is `1` too. This is the derivation of the reciprocity formula from the
Artin reciprocity law described by Moore (see Sources below).

## The finite places

The private lemma `finiteHilbert_eq_kummerCharacter` treats a finite abelian extension
`L/K`, an element `β : L` with `β ^ n = b` and a height-one prime `v` of `𝓞 K`. It shows

`finiteHilbertSymbol hζ v a b = kummerCharacter hζ hβ (A_v(a))⁻¹`,

where `A_v(a)` is `chosenFinitePlaceArtinMonoidHom v` applied to the `v`-component of the
principal idèle of `a`.

- Let `w = chosenFinitePlaceExtension v` be the chosen place of `L` above `v`. Let `C` be
  the completion of `K` at `v` and `E = LocalizedCompletion` the completion of `L` at `w`,
  a finite abelian extension of `C`. Let `j : L →+* E` be the localization map
  (`AbsoluteValue.toAlgebraicLocalization`). It is compatible with the embeddings of `K`,
  so `j β` is an `n`-th root of the image of `b` in `E`.
- The decomposition group of `w` is identified with `Gal(E/C)` by
  `decompositionGroupEquivAlgebraicLocalizationAut`. Let `τ` be the local Artin image
  `geometricFiniteArtin C E a` of `a` and `σ` the corresponding element of the
  decomposition group. The lemma `localArtinInput_principal` (through
  `finitePlaceLocalArtinInput_units_map_algebraMap`) shows that the local input of the
  `v`-component of the principal idèle of `a` is the image of `a` in `C`. Hence
  `A_v(a) = σ`.
- The equivalence intertwines the two actions on `β`
  (`localizationRamificationGroups_decompositionGroupEquiv_toLocalization`), so
  `τ⁻¹ (j β) = j (σ⁻¹ β)`.
- `algebraMap_finiteHilbertSymbol` identifies the image of `finiteHilbertSymbol` in `C`
  with the local symbol `hilbertNormResidue`. By `algebraMap_hilbertNormResidue` the image
  of that symbol in `E` is `arithmeticFiniteArtin C E a (j β) / j β`. By
  `arithmeticFiniteArtin_eq_inv` the arithmetic Artin map is the inverse of the geometric
  one, so this quotient is `τ⁻¹ (j β) / j β = j (σ⁻¹ β / β)`. By
  `algebraMap_kummerCharacter`, `σ⁻¹ β / β` is the image of the Kummer character at `σ⁻¹`.
  Injectivity of `K → C → E` gives the equality in `rootsOfUnity n K`.

Thus the finite symbols, which use the arithmetic normalization of the local Artin map,
are the Kummer character at the inverses of the chosen local Artin factors, which use the
geometric normalization.

## The infinite places

Let `w = chosenInfinitePlaceAbove v` be the chosen infinite place of `L` above an infinite
place `v` of `K`, and `A_v(a)` the value of `chosenInfinitePlaceArtinMonoidHom v` on the
`v`-component of the principal idèle of `a`.

- `realCompletion_principal` identifies the image of that component under the real
  completion isomorphism with the real embedding of `a`.
- `infiniteArtin_inv_action`: at a real place `v`, `w.embedding (A_v(a)⁻¹ β)` is the complex
  conjugate of `w.embedding β` if `w` is ramified over `v` and `a` is negative at `v`, and
  is `w.embedding β` otherwise. If `w` is ramified, the Artin factor is `1` on positive
  reals and the conjugation `ramifiedInfinitePlaceConjugation` on negative reals
  (`infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified`). Through `w.embedding` the
  Artin factor of `-1` acts as complex conjugation
  (`chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified`). If `w` is
  unramified, the Artin homomorphism is trivial
  (`infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified`).
- `star_of_square_eq_real`: if `z ^ 2` is a real number `r`, then the conjugate of `z` is
  `-z` when `r < 0` and `z` otherwise.
- `infiniteHilbert_eq_kummerCharacter` shows
  `infiniteHilbertSymbol hζ v a b = kummerCharacter hζ hβ (A_v(a))⁻¹` for every Galois
  extension `L/K` containing `β`.
  - At a complex place, `w` is unramified, so the Artin factor is `1`, and
    `infiniteHilbertSymbol_of_isComplex` makes the Hilbert symbol `1`.
  - At a real place, the real embedding of a primitive `n`-th root of unity forces
    `n = 1` or `n = 2` (`exists_isPrimitiveRoot_real_iff`). For `n = 1` the group
    `rootsOfUnity 1 K` is trivial. For `n = 2`, `w.embedding β` squares to the real image
    of `b`. If `b` is negative at `v`, then `w` is not real, so it is ramified over `v`.
    Then `A_v(a)⁻¹` negates `w.embedding β` exactly when `w` is ramified and `a` and `b`
    are both negative at `v`. The Kummer character is then `-1` exactly when `a` and `b`
    are both negative at `v`, which is the value given by
    `coe_infiniteHilbertSymbol_of_isReal`.

## The product formula

The theorem `numberFieldHilbertProduct` takes `L = radicalField K n b`, the field generated
over `K` by the roots of `X ^ n - b` in an algebraic closure. This is a number field and an
abelian Galois extension of `K` (`isAbelianGalois_radicalField`). For `β` it takes the
root `rootOfSplitsXPowSubC`. Let `χ` be the Kummer character composed with inversion on
`Gal(L/K)`, a homomorphism because the group is commutative. The two lemmas above give

- `finiteHilbertSymbol hζ v a b = χ (A_v(a))` for every finite place `v`, and
- `infiniteHilbertSymbol hζ v a b = χ (A_v(a))` for every infinite place `v`.

The finite Artin factors of an idèle have finite multiplicative support
(`finitePlaceArtinFactors_hasFiniteMulSupport`). Composing with `χ`, which sends `1` to
`1`, preserves this, which proves the first clause. For the second clause, `χ` commutes
with the finite product and, by the finite support, with the finitary product
(`MonoidHom.map_finprod`). So the product of the local Hilbert symbols is `χ` of
`(∏ v, A_v(a)) * (∏ᶠ v, A_v(a))`. That product is `1` by the global Artin product formula
for principal idèles, applied by `character_product_principal` via
`globalArtinMonoidHom_principalIdele` in
`Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility`.

## Sources

- C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
  Mathématiques de l'IHÉS 35 (1968), §7, printed pp. 185–186 (PDF pp. 29–30). Literature
  ID `moore-1968-group-extensions`, SHA-256
  `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`. On printed p. 185
  Moore defines the global reciprocity map as the product of the local reciprocity maps
  and states the Artin reciprocity law that it is trivial on `k*`. On printed p. 186 he
  defines the norm residue symbol as `(a, b)_v = s_v(b)(φ_v(a))`, the Kummer character of
  `b` at the local reciprocity image of `a`. He then states the reciprocity formula
  `∏_v b_v(x, y) = 1` for `x, y ∈ k*` as a corollary of the reciprocity law. The proof here
  follows this derivation directly for `n`-th roots of unity, in the Kummer extension
  generated by an `n`-th root of `b`.
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72
  (1971). Literature ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`. Remark 15.10,
  printed p. 152 (PDF p. 154), describes the `n`-th power norm residue symbol through the
  Kummer pairing `σ(ⁿ√β)/ⁿ√β` composed with the norm residue isomorphism of local class
  field theory. Remark 15.9, printed p. 151 (PDF p. 153), relates it to the Brauer-group
  description. §16, printed p. 156 (PDF p. 158), states the reciprocity formula
  `∏_v (x, y)_v ^ (m(v)/m) = 1` over the discrete valuations and the real places.
