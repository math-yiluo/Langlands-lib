# A fixed conjugate of a cocharacter in its unipotent orbit

The module `Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate` shows the following. Let a
finite group `Γ` act on a group scheme `G` by endomorphisms. Let `φ` be a cocharacter whose
translates by `Γ` are conjugate to `φ` by points of the unipotent subgroup `U(φ)` over the base.
Then some conjugate of `φ` by such a point is fixed by `Γ`, provided the order of `Γ` is
invertible on the points of `U(φ)`. This is the coprime-order vanishing of a nonabelian
`H¹(Γ, U(φ))`, applied to the cocycle that compares `φ` with its translates.

Points "over the base" are morphisms `Over.mk (𝟙 S) ⟶ G.X`. `Int g` is `G.innerIso g`.

## Centralizer and unipotent subgroup

- `mem_centralizer_of_comp_innerIso_hom_eq` and `comp_innerIso_hom_eq_of_mem_centralizer`: a
  point `x` over the base satisfies `χ ≫ Int x = χ` exactly when it lies in the centralizer
  `Z(χ)`. Both directions compare `x * χ(t) * x⁻¹` with `χ(t)` on the point
  `snd : Over.mk (𝟙 S) ⊗ Gm ⟶ Gm`, which is the universal point of `Gm`.
- `eq_one_of_mem_unipotent_of_mem_centralizer`: if `G` is separated, `U(χ)` and `Z(χ)` meet
  trivially on points over any test scheme. A point of `Z(χ)` has a limit at `0` equal to itself
  (`hasLimit_of_mem_centralizer`), and a point of `U(χ)` has limit `1`. These limits are unique
  because `G` is separated.
- `exists_mem_unipotent_comp_innerIso_hom_eq`: if `G` is separated, conjugating `χ` by a point
  `g` of the parabolic `P(χ)` over the base is the same as conjugating it by the point
  `g * (lim g)⁻¹` of `U(χ)`. Here `lim g` lies in `Z(χ)` (`limit_mem_centralizer`,
  `mul_inv_limit_mem_unipotent`).
- `mem_unipotent_comp_innerIso_hom_iff`: on points over the base, `U(χ ≫ Int g) = g U(χ) g⁻¹`.
  This is `mem_unipotent_conj`.
- `innerIso_hom_comp`: for an endomorphism `f` of `G`, `Int h ≫ f = f ≫ Int (h ≫ f)`. It is
  checked on points.

## The fixed conjugate

- `exists_mem_unipotent_comp_innerIso_hom_fixed`. The hypotheses are:
  - `θ : Γ → (G ⟶ G)` with `θ (γ * δ) = θ δ ≫ θ γ`, so that `φ ↦ φ ≫ θ γ` is a left action on
    cocharacters;
  - a natural number `n'` such that `x ^ (|Γ| * n') = x` for every cocharacter `ψ` and every point
    `x` of `U(ψ)` over the base;
  - the points of `U(φ)` over the base form a solvable group;
  - points `u₀ γ` of `U(φ)` over the base with `φ ≫ θ γ = φ ≫ Int (u₀ γ)`.

  Under these hypotheses some point `w` of `U(φ)` over the base makes `φ ≫ Int w` fixed by every
  `θ γ`. `G` is assumed separated. The proof applies the abstract fixed-point theorem
  `Langlands.GroupTheory.exists_fixed_of_isSolvable` to the following data:
  - the set of cocharacters of `G`;
  - the action `g • ψ = ψ ≫ Int g` of the points of `G` over the base;
  - the action `ψ ↦ ψ ≫ θ γ` of `Γ`;
  - the subgroups `U(ψ)` of points over the base.

  The compatibility hypotheses of that theorem are `innerIso_hom_comp`, `unipotent_le_comap`
  (an endomorphism maps `U(ψ)` into `U(ψ ≫ θ γ)`), `mem_unipotent_comp_innerIso_hom_iff`, and
  the freeness of the action of `U(ψ)` on `ψ`. Freeness follows from the first two items of the
  previous section.
- `exists_mem_unipotent_comp_innerIso_hom_fixed_of_coprime`: the same conclusion over a field `K`
  of characteristic `p`, for `G` affine and locally of finite type over `K` and `|Γ|` prime to
  `p`. The points of every `U(ψ)` have exponent dividing `p ^ (E + 1)` for a uniform `E`
  (`exists_pow_eq_one_of_mem_unipotent`). `n'` is chosen with
  `|Γ| * n' ≡ 1 (mod p ^ (E + 1))` (`Nat.exists_mul_mod_eq_one_of_coprime`). Solvability is
  `isSolvable_unipotent_carrier`. An affine morphism is separated, which gives the separatedness
  hypothesis.
