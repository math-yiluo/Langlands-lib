# Surjectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)`

Module `Langlands.Endoscopy.Rigid.ClassMap.Surjective`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 3.2 (printed p. 572): for a finite multiplicative group `Z` over a local field `F`,
`ξ* : Hom(u, Z)^Γ → H²(Γ, Z)`, `φ ↦ φ_*(ξ)`, is surjective. Kaletha's proof dualises:
under Poitou–Tate duality the dual of `ξ*` is the inclusion
`lim X^*(Z)^Γ/N_{E/F} X^*(Z) → lim X^*(Z)/N_{E/F} X^*(Z)`. The Lean proof builds a preimage
explicitly at one finite level `u_{E/F,n}`. It uses duality only through a coboundary criterion
taken as a hypothesis: a `2`-cocycle with values in `A` is a coboundary once its push-forward
along every Galois-equivariant character `A → Kˣ` has invariant `0`.

Conventions are as in `Langlands.Endoscopy.Rigid.ClassMap.Injective`. `Z` is a finite
commutative group `A` with a Galois action that is locally constant in `σ`. Classes in
`H²(Γ, Z)` are represented by `IsTwoCocycle` functions `c : Γ → Γ → A`, and equality of classes
is `IsTwoCoboundary`. `HasInvariant inv f q` says that the locally constant cocycle
`f : Γ → Γ → Kˣ` has class with invariant `q ∈ ℚ/ℤ`.

## Main theorem

`classMap_surjective hinv W hW hs hps hξ hA hD1 c hc`. Here `inv` is a local invariant, `W` is
a canonical extension with a continuous section `s` and its cocycle `ξ`, and `A` is a finite
module with locally constant action (`hA`). `hD1` is the coboundary criterion above. Then for
every `2`-cocycle `c` there is an algebraic Galois-equivariant `φ : u(K) → A` with
`c · (φ ∘ ξ)⁻¹` a coboundary.

## Auxiliary declarations

- Helpers: `units_smul_eq_map`; `isLocallyConstant_pi_of_forall` and
  `isLocallyConstant_prod_of_forall` (local constancy of finite tuples and finite products);
  `exists_nat_rationalClass_eq` (an element of `ℚ/ℤ` killed by `n` is the class of `k/n` with
  `k : ℕ`); `pow_eq_pow_of_rationalClass_eq` (if `a/n ≡ b/n` and `ζ^n = 1` then `ζ^a = ζ^b`).
- Invariants: `unitsCocycleFunction_add`, `unitsCocycleFunction_neg`. `HasInvariant.unique`: the invariant
  of a cocycle is unique. `HasInvariant.mul_of_add`, `HasInvariant.inv_of_add`: for an additive
  local invariant, invariants add under pointwise products and change sign under inverses.
  `exists_hasInvariant`: every locally constant `2`-cocycle `Γ × Γ → Kˣ` has an invariant.
- Quotient `Γ_{E/F} = Γ/N`: `exists_out_smul`, `exists_out_mul`, `prod_out_mul_right`,
  `prod_smul_eq`, `smul_finset_prod_univ`. These reindex products over `Γ/N` computed on
  representatives `x.out`.
- Norms of characters: `equivariantCharacters F K A` is the subgroup of characters with
  `χ(σ a) = σ(χ(a))`, the Galois invariants of `X^*(Z)`. `twistCharacter g χ` is
  `a ↦ g⁻¹(χ(g a))`. `levelCharacterNorm i χ = ∏_{x ∈ Γ/N} twistCharacter x.out χ` is `N_{E/F} χ`.
  `levelCharacterNorm_mem`: `N_{E/F} χ` is equivariant when `N` acts trivially on `A` and on `μ_n`.
  `normCochain` and `levelCharacterNorm_comp_eq`: if `c` is invariant under right multiplication by `N`
  in its first variable, then `N_{E/F} χ ∘ c` is the coboundary of the locally constant cochain
  `σ ↦ ∏_x x⁻¹(χ(c(x, σ)))`.
- `exists_beta` (with `hasEnoughRootsOfUnity_of_ne_zero`, `finite_monoidHom_units`,
  `exists_apply_eq_of_subgroup`). Let `λ` be additive on a subgroup `E` of characters and vanish
  on norms. Then there is `β ∈ A` with `N(χ)(β) = 1` for every `χ`, and, for `χ ∈ E`,
  `χ(β) = ζ^k` with `k/n ≡ -λ(χ)`. Every homomorphism `E → Kˣ` is evaluation at some `β`: it
  extends to all characters (`MonoidHom.domRestrict_surjective`), and `A` is its own double
  dual (`CommGroup.monoidHomMonoidHomEquiv`).
- `rootPow ζ β`: on `μ_n` this is the homomorphism `μ_n → A`, `ζ ↦ β` (`rootPow_eq`,
  `rootPow_mul`, `apply_rootPow`).
- `levelPsiR`, `levelPsi`: the homomorphism `u_{E/F,n}(K) → A` induced by
  `f ↦ ∏_x x(rootPow ζ β (x⁻¹ f(x)))` on `R_{E/F}[n](K) = Maps(Γ/N, μ_n)`. It kills the
  constant maps (`levelPsiR_eq_one_of_mem`): a character `χ'` of `A` takes the value
  `N(χ')(rootPow ζ β y)` there, which is `1`. `levelPsi_smul`: it is Galois equivariant.
  `apply_levelPsiR`, `exists_comp_levelPsi_eq`: for `χ ∈ E` with `χ(β) = ζ^k`, the pull-back
  `χ ∘ levelPsi` is the character `k · N_{E/F}`.
- `isLocallyConstant_smul_units`, `exists_level`: there is a level `i = (N, n)` with `N` acting
  trivially on `A` and on `ζ`, and `c(σν, τ) = c(σ, τ)` for `ν ∈ N`. Here `N` is an open normal
  subgroup inside the open stabilisers and inside a subgroup on which `c` is invariant
  (`ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant`).
- `IsTwoCocycle.mul` and `IsTwoCocycle.inv` from `GerbeCocycles` give closure under products
  and inverses. `UExtension.isTwoCocycle_comp` shows that the push-forward `φ ∘ ξ_s` of the
  cocycle of a continuous section along an algebraic equivariant `φ` is a cocycle.

## Proof of `classMap_surjective`

1. Put `n = |A|`, so `a^n = 1` on `A`. Take a primitive `n`-th root of unity `ζ ∈ Kˣ`
   (`exists_isPrimitiveRoot_units`) and a level `i = (N, n)` from `exists_level`. Then `N` fixes
   all of `μ_n`.
2. For `χ ∈ E = equivariantCharacters F K A`, the cocycle `χ ∘ c` has an invariant `λ(χ)`. The
   map `λ` is additive on `E`, because `inv` is additive (`IsLocalInvariant.map_add`) and
   invariants are unique. It vanishes on norms: `N_{E/F} χ ∘ c` is a coboundary
   (`levelCharacterNorm_comp_eq`), so its invariant is `0` (`hasInvariant_eq_zero_of_coboundary`).
3. `exists_beta` gives `β`. Put `φ = levelPsi ∘ levelProj i`. It is algebraic and Galois
   equivariant.
4. `W.IsCanonical inv` gives a continuous section `s₀` with cocycle `ξ₀` whose push-forwards
   along `k · N_{E/F}` have invariant `-k/n`. By `UExtension.isTwoCoboundary_div_comp_iff` it
   suffices to show that `d = c · (φ ∘ ξ₀)⁻¹` is a coboundary. `d` is a cocycle.
5. For `χ ∈ E` with `χ(β) = ζ^k`, `χ ∘ φ ∘ ξ₀ = (k · N_{E/F}) ∘ levelProj i ∘ ξ₀` has invariant
   `-k/n = λ(χ)`. So `χ ∘ d` has invariant `λ(χ) - λ(χ) = 0`, and `hD1` makes `d` a coboundary.
