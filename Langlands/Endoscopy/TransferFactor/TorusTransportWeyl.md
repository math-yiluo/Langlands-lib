# Transport of tori: the Weyl argument for admissible embeddings

Module `Langlands.Endoscopy.TransferFactor.TorusTransportWeyl`.

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), proof of
Theorem 3.7.A (pp. 28–29). Two admissible embeddings `T_H → T` and `T_H → T'` are related by an
inner automorphism `Int(x)` carrying `T` to `T'`. Over a separable closure, each embedding is
`ῑ_H(T̄_H) → ῑ(T̄)` after conjugating split maximal tori, and the two composites can only differ
by an element of the Weyl group `Ω_H` of `T_H` in `H`. That element lies in `Ω` (LS §1.2–1.3,
`Ω_H ⊂ Ω`). It also fixes a strongly `G`-regular point, so it is trivial. This module proves the
argument over a field `K` (in the application, a separable closure). The inclusion `Ω_H ⊂ Ω`
comes from a correspondence of coroots and roots along the map `L : T̄_H → T̄` of split tori.

Notation: `Int(g)` is `GroupScheme.innerIso g`; `groupHom` turns a homomorphism of commutative
group schemes into one of group schemes. A point `n` normalizes `i : T → G` with automorphism
`θ` of `T` when `IsNormalizingPoint i n θ`, that is `i ∘ Int(n) = θ ∘ i`.

## Bookkeeping

- `groupHom_comp_groupHom` (`rfl`): `groupHom (f ≫ g) = groupHom f ≫ groupHom g`.
- `groupHom_inv_comp_eq_of_comp_eq`: if an isomorphism `e : A ≅ B` satisfies
  `groupHom e.hom ≫ j = j₀ ≫ Int(g)`, then `groupHom e.inv ≫ j₀ = j ≫ Int(g⁻¹)`.

## Lifting the Weyl group of `H` along `L`

`exists_normalizingPoint_comp_eq_of_coroots`. Over a field `K`, let `iH : T̄_H → H` be a split
maximal torus of a connected reductive `H`, with root datum `P` (`IsRootDatumOf iH P`). Let
`i : T̄ → G` be a split torus with `IsRootDatumOf i R`, and `L : T̄_H → T̄` a homomorphism such
that for every index `j` of `P` there is an index `a` of `R` with `L ∘ β_j^∨ = α_a^∨` and
`⟨α_a, L ∘ y⟩ = ⟨β_j, y⟩` for every cocharacter `y` of `T̄_H`. Then for every point `nH` that
normalizes `iH` with automorphism `σ`, there are a point `n` and an automorphism `θ` of `T̄`
with `IsNormalizingPoint i n θ` and `L ∘ σ = θ ∘ L`.

Proof.
1. Precomposition with `L` on characters and postcomposition on cocharacters are adjoint for
   the two pairings (`latticePairing_comp_hom`).
2. `σ` acts on characters by an element `w` of the Weyl group of `P`. This uses
   `GroupScheme.weylGroup`, which identifies the image of the normalizer with the Weyl group.
3. For each reflection `s_j` of `P`, take `a` from the hypothesis and the normalizing point of
   `i` for `s_{α_a}` that `IsRootDatumOf i R` provides. Its automorphism `θ` satisfies
   `L ∘ θ^* χ = s_j (L ∘ χ)` on characters `χ` of `T̄`. Here `map_reflection_of_adjoint`
   applies, and the equality of the two coroot functionals follows from perfectness of `P`'s
   pairing.
4. `exists_normalizingPoint_of_mem_weylGroup` turns these reflections into a point `n`
   normalizing `i` with an automorphism `θ` realizing `w`. Comparing the two actions on
   characters of the split torus `T̄` (`IsSplitTorus.hom_ext_of_characters`) gives
   `L ≫ θ.inv = σ.inv ≫ L`. Rearranging gives `σ.hom ≫ L = L ≫ θ.hom`.

## The Weyl argument

`comp_eq_comp_of_weyl`. Over a field `K`, let `ῑ : T̄ → G` and `ῑ_H : T̄_H → H` be split tori,
`ῑ_H` maximal in a connected reductive `H`, with root data `R` and `P` and `L : T̄_H → T̄` as
above. Let `i : T → G` (a monomorphism), `i' : T' → G`, `i_H : T_H → H`, `i'_H : T'_H → H` be
tori, and let `e : T̄ ≅ T`, `e' : T̄ ≅ T'`, `e_H : T̄_H ≅ T_H`, `e'_H : T̄_H ≅ T'_H` be isomorphisms
that are conjugations by points `g, g', g_H, g'_H`:
`groupHom e.hom ≫ i = ῑ ≫ Int(g)` and similarly for the others. Let `f : T_H → T` and
`f' : T'_H → T'` satisfy `e_H ≫ f = L ≫ e` and `e'_H ≫ f' = L ≫ e'`. Let `φ : T ≅ T'` satisfy
`groupHom φ.hom ≫ i' = i ≫ Int(x)`, and `ψ : T_H ≅ T'_H` satisfy `groupHom ψ.hom ≫ i'_H = i_H`.
Suppose `t ∈ T(K)` has the property that every `y ∈ G(K)` commuting with `i(t)` lies in the
image of `i`, that `t = f(δ)` for some `δ ∈ T_H(K)`, and that `f'(ψ(δ)) = φ(t)`. Then
`f ≫ φ.hom = ψ.hom ≫ f'`.

Proof.
1. `σ_H = e_H ≫ ψ ≫ e'_H⁻¹` is induced by the point `g'_H⁻¹ g_H`, which normalizes `ῑ_H`.
2. `exists_normalizingPoint_comp_eq_of_coroots` gives `n` normalizing `ῑ` with automorphism
   `θ` and `σ_H ≫ L = L ≫ θ`. Together with the relations for `f` and `f'`, this yields
   `f ≫ e⁻¹ ≫ θ ≫ e' = ψ ≫ f'`.
3. `τ = e⁻¹ ≫ θ ≫ e' ≫ φ⁻¹` is an automorphism of `T` induced by the point `x⁻¹ g' n g⁻¹`,
   which normalizes `i`. By step 2 and the hypotheses on `δ`, `τ` fixes `t`.
4. `eq_refl_of_isNormalizingPoint_of_fixes` uses the centralizer hypothesis on `t` to show
   that `τ` is the identity. So `e⁻¹ ≫ θ ≫ e' = φ`, and step 2 gives the claim.
