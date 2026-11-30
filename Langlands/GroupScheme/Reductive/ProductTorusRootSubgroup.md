# Root subgroups for a product of two tori

This module compares the root subgroups (`RelativeRoot.subgroup`) of a homomorphism
`i : S → G` from a commutative group scheme with those of its restrictions to two pieces of `S`.
It then derives a commutation criterion for root subgroups of the two factors of a product of
split tori.

For a character `a` of `S`, a point `g : T → G` lies in `RelativeRoot.subgroup i a` when there
is a morphism `e : T × 𝔸¹ → G` (an extension to the affine line) whose restriction along
`id_T × a : T × S → T × 𝔾_m ⊆ T × 𝔸¹` is the conjugation orbit
`(t, s) ↦ i(s) g(t) i(s)⁻¹` (`IsOrbitExtension`), and whose value along the zero section is `1`.

## Statements

- `mem_subgroup_of_decomposition`: let `e₁ : S₁ → S`, `π₁ : S → S₁`, `e₂ : S₂ → S` and
  `π₂ : S → S₂` be homomorphisms with `π₁ ≫ e₁ + π₂ ≫ e₂ = 𝟙 S`. Suppose `g` lies in the root
  subgroup of `e₁ ≫ i` for a character `a` of `S₁` and commutes with the image of `e₂ ≫ i`, that
  is, lies in the fixed subgroup of conjugation by `e₂ ≫ i`. Then `g` lies in the root subgroup
  of `i` for `π₁ ≫ a`, with the same extension to the affine line.
- `mem_subgroup_prodFst` and `mem_subgroup_prodSnd`: the special case
  `S = CommGroupScheme.prod S₁ S₂`, with the inclusions and projections of the factors and
  `CommGroupScheme.prod_decomposition`.
- `eq_zero_of_nsmul_eq_zero`: the character lattice of a split torus over a field has no
  torsion. The integer-valued pairing with cocharacters is perfect
  (`latticePairing_isPerfPair_of_split`), so a character is determined by its pairings, and
  `n • a = 0` with `n > 0` makes every pairing of `a` vanish.
- `eq_zero_of_latticePairing_eq_zero`: by the same perfectness, a character of a split torus
  that pairs to zero with every member of a spanning set of cocharacters is zero.
- `commute_of_prod_no_strict_combinations`: let `S₁` and `S₂` be split tori over a field `k`,
  `G` smooth and affine over `k`, and `i : S₁ × S₂ → G`. Let `a ≠ 0` be a character of `S₁` and
  `b ≠ 0` one of `S₂`. Suppose no combination `n (a ∘ pr₁) + m (b ∘ pr₂)` with `n, m > 0` is a
  root of `i`. Take a point `x` of the root subgroup of the first factor for `a` that commutes
  with the image of the second factor, and a point `y` of the root subgroup of the second
  factor for `b` that commutes with the image of the first factor. Then `x` and `y` commute.

## Proofs

For the decomposition statement, write a point `s` of `S` as `s₁ s₂` with
`s₁ = e₁(π₁(s))` and `s₂ = e₂(π₂(s))` (`comp_groupHom_add`). Since `g` commutes with
`i(s₂)`, the orbit map `T × S → G` of `g` under `i` is the orbit map `T × S₁ → G` of `g` under
`e₁ ≫ i` precomposed with `id_T × π₁`. The given extension `e : T × 𝔸¹ → G` satisfies
`e ∘ (id_T × a) = orbit of g under e₁ ≫ i` on `T × S₁`. Precomposing this identity with
`id_T × π₁` changes the character from `a` to `π₁ ≫ a`, and gives
`e ∘ (id_T × (π₁ ≫ a)) = orbit of g under i` on `T × S`. Thus the same extension `e`, with the
same value `1` along the zero section, witnesses membership in the root subgroup of `i` for
`π₁ ≫ a`.

The commutation criterion applies
`RootPairNoncommutation.commute_of_no_strict_combinations` to `i` on the split torus
`S₁ × S₂` (`IsSplitTorus.tensor`) and the characters `a ∘ pr₁` and `b ∘ pr₂`. The two points
lie in the corresponding root subgroups by the product statements. The two characters are
nonzero because they restrict to `a` and `b` on the factors. No combination
`n (a ∘ pr₁) + m (b ∘ pr₂)` with `n, m > 0` is zero: its restriction to the first factor is
`n a`, which is nonzero because the character lattice of `S₁` has no torsion.

## Use

The type E₆ case of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8,
printed pp. 383–384, constructs the group `H = [C, C]` and the complementary group `B` over the
field of definition, where `H` and `B` need not be split. For this construction, work over an
algebraic closure; the Library's application uses the separable closure of a field of
characteristic zero, which is algebraically closed. There the base changes of `H` and `B` have
split maximal tori `S₁` and `S₂`, and `S₁ × S₂` maps to a maximal torus of `G` by the sum of the
two torus maps. In that application each group centralizes the other factor's torus: `H` lies in
the centralizer of a cocharacter `ν` of the maximal torus of `G`, and every root of `G` that
vanishes on `ν` also vanishes on the cocharacters of `S₂`, so points of `H` are fixed by
conjugation by `S₂`; and `B` lies in the centralizer of the image of `S₁`. This fixedness puts a
point of the root subgroup of `H` for a root `α` of `S₁` into the root subgroup of the product
torus for the character `α ∘ pr₁` pulled back along the first projection, and similarly for `B`,
a root `β` of `S₂` and `β ∘ pr₂`. Commutation of the two torus images alone would not suffice:
in `SL₃` the tori `diag(t, t⁻¹, 1)` and `diag(1, u, u⁻¹)` commute, but conjugation by the second
sends `I + E₁₂` to `I + u⁻¹E₁₂`, so the orbit of this point is not a function of the first
projection's character. The criterion then shows that the two root subgroups commute when no
combination `n (α ∘ pr₁) + m (β ∘ pr₂)` with `n, m > 0` is a root of the product torus in `G`.
By `mem_roots_comp_iff`, these roots are the nonzero restrictions to `S₁ × S₂` of roots of the
maximal torus of `G`; so it suffices that no root of `G` restricts to `n α` on `S₁` and to
`m β` on `S₂`.
