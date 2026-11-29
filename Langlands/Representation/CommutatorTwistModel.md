# Twisting a representation to make it trivial on a finite-index normal subgroup

Module `Langlands.Representation.CommutatorTwistModel`, namespace
`Langlands.CommutatorTwistModel`.

## Main result

`exists_model`. Hypotheses:

- `E` is an algebraically closed field of characteristic zero;
- `G` is a group, `Z ≤ G` a subgroup containing every commutator
  (`hZ : ∀ g h, g * h * g⁻¹ * h⁻¹ ∈ Z`), and `N ≤ G` a normal subgroup of finite index;
- `ρ : Representation E G V` on a finite-dimensional space `V`, trivial on `N ⊓ Z`
  (`hρ : ∀ x ∈ N, x ∈ Z → ρ x = 1`).

Conclusion: there is a representation `σ : Representation E G V` on the same space with
`σ n = 1` for every `n ∈ N`, and, for every subgroup `H ≤ Z`,

`finrank E (σ.comp H.subtype).invariants = finrank E (ρ.comp H.subtype).invariants`.

In the application (`Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof`), `G`
is the absolute inertia group of a nonarchimedean local field, `Z` its wild inertia subgroup (all
commutators of inertia are wild, since inertia modulo wild inertia is abelian), and `N` an open
normal subgroup of finite index on which an `ℓ`-adic representation is close to the identity. The
theorem then replaces a continuous `ℓ`-adic representation of inertia by one with finite image
that has the same fixed-space dimensions under every subgroup of wild inertia, in particular
under the upper ramification groups of positive index.

The construction is the twist by tame characters described for
`FiniteInertiaPositiveBreakModelStatement` in the Markdown page of
`Langlands.Correspondence.Laumon.SlopeIntegrality`, in a purely algebraic form: no topology and no
lattice are used, the scalar character of `N` on a minimal stable subspace is extended to `G`
as an abstract character trivial on `Z` (through the abelian group `G ⧸ Z` and the divisibility
of `Eˣ`), and the twisting characters, being trivial on `Z`, do not change the restrictions to
`Z`.

## Proof

The proof is by strong induction on `finrank E V` (`exists_model_of_finrank_eq`, which
`exists_model` specialises).

1. If `V` is zero, take `σ = ρ`.
2. Otherwise choose a nonzero `ρ`-stable subspace `U` of minimal dimension (`Nat.find` on the
   dimensions of nonzero stable subspaces). Every nonzero stable subspace of `U` equals `U`.
3. For `n ∈ N` and `g ∈ G`, the commutator `n g n⁻¹ g⁻¹` lies in `Z` (by `hZ`) and in `N`
   (by normality), so `ρ n` commutes with `ρ g` (`commute_of_mem`).
4. `exists_smul_of_minimal` (Schur's lemma for the minimal subspace): an endomorphism `T` that
   commutes with every `ρ g` and preserves `U` acts on `U` by a scalar. The restriction of `T`
   to `U` has an eigenvalue `c` (`Module.End.exists_eigenvalue`, `E` algebraically closed), and
   `U ⊓ ker (T - c)` is a nonzero stable subspace of `U`, hence equals `U`.
5. So each `n ∈ N` acts on `U` by a scalar `c n`. Comparing on a fixed nonzero vector of `U`
   shows that `c` is multiplicative; as `N` is a group it is a character `cu : N →* Eˣ`
   (`MonoidHom.toHomUnits`), trivial on `N ⊓ Z` because `ρ` is.
6. `exists_extend_character` extends `cu` to a character `ψ : G →* Eˣ` trivial on `Z`.
7. On `U` take the twist `σU = twist ψ⁻¹ (ρ.subrepresentation U hU)`, i.e. `g ↦ ψ(g)⁻¹ • ρ g`.
   It is trivial on `N`, and it agrees with `ρ` on `Z` since `ψ` is trivial there.
8. The quotient `ρ.quotient U hU` on `V ⧸ U` is trivial on `N ⊓ Z` and has smaller dimension,
   so by induction it has a model `σQ`.
9. The product `σU.prod σQ` on `U × (V ⧸ U)` is trivial on `N`. This space has the dimension
   of `V` (`Submodule.finrank_quotient_add_finrank`), so a linear equivalence
   `e : U × (V ⧸ U) ≃ₗ V` (`LinearEquiv.ofFinrankEq`) carries it to `σ = transport e (σU.prod σQ)`
   on `V`.
10. For `H ≤ Z`: the image of `ρ` on `H` is finite (`finite_range_comp_subtype`), so by
    `finrank_invariants_eq_add` the dimension of `H`-invariants of `V` is the sum of those of
    `U` and of `V ⧸ U`. These equal the dimensions of the `H`-invariants of `σU` (equal to
    `ρ` on `H`) and of `σQ` (induction), and the sum is the dimension of the invariants of
    the product (`finrank_prod_invariants`) and of its transport
    (`finrank_invariants_transport`).

## Auxiliary results

- `finite_range_comp_subtype (f : G →* M) Z N (hf : ∀ x ∈ N, x ∈ Z → f x = 1)`: for `N` normal of
  finite index, `Set.range (f.comp Z.subtype)` is finite. The restriction of `f` to `Z` factors
  through the finite quotient `Z ⧸ N.subgroupOf Z` (`QuotientGroup.lift`).
- `exists_invariant_lift ρ hfin U hU q hq`: for a representation `ρ` of a group `H` with finite
  image, over a field of characteristic zero, every invariant vector `q` of `V ⧸ U` (`U` stable)
  is the image of an invariant vector of `V`. Lift `q` to `v` and average: with `S` the finite set
  `Set.range ρ`, the vector `(card S)⁻¹ • ∑ s ∈ S, s v` is invariant because left multiplication by
  `ρ h` permutes `S` (`Finset.sum_nbij'`), and it maps to `q` because each `s v` does.
- `finrank_invariants_eq_add ρ hfin U hU`: under the same hypotheses, with `V`
  finite-dimensional, `finrank ρ.invariants = finrank (ρ.subrepresentation U hU).invariants +
  finrank (ρ.quotient U hU).invariants`. Rank–nullity for the map from `ρ.invariants` to `V ⧸ U`:
  its range is the invariants of the quotient (by `exists_invariant_lift`) and its kernel is
  linearly equivalent to the invariants of the subrepresentation.
- `twist ψ ρ` (definition): the representation `g ↦ (ψ g : E) • ρ g` for a character
  `ψ : G →* Eˣ`; `twist_apply` is its formula.
- `finrank_prod_invariants ρ σ`: the invariants of `ρ.prod σ` on `V × W` have dimension
  `finrank ρ.invariants + finrank σ.invariants`, through the evident linear equivalence with
  `ρ.invariants × σ.invariants`.
- `divisibleBy_additive_units` (definition, a `DivisibleBy (Additive Eˣ) ℤ` structure): `Eˣ` is
  divisible for `E` algebraically closed, since `IsAlgClosed.exists_pow_nat_eq` gives `n`-th roots
  of units for `n > 0` (`rootableByOfPowLeftSurj`, then `Group.rootableByIntOfRootableByNat`).
- `normal_of_commutator_mem Z hZ`: a subgroup containing every commutator is normal, as
  `g z g⁻¹ = (g z g⁻¹ z⁻¹) z`.
- `exists_extend_character Z N hZ c hc`: a character `c : N →* Eˣ` trivial on `N ⊓ Z`
  extends to `ψ : G →* Eˣ` with `ψ n = c n` on `N` and `ψ z = 1` on `Z`. The quotient `G ⧸ Z`
  is commutative (the commutators lie in `Z`). The character `c` factors through the image of
  `N` in `G ⧸ Z` (`MonoidHom.liftOfSurjective` on `rangeRestrict`), and extends from this
  subgroup to the abelian group `G ⧸ Z` because the divisible group `Additive Eˣ` is an injective
  `ℤ`-module (`Module.Baer.of_divisible`, `Module.Baer.extension_property_addMonoidHom`). Compose
  with `G → G ⧸ Z`.
- `transport e σ` (definition) for `e : W ≃ₗ[E] V`: the representation `g ↦ e ∘ σ g ∘ e⁻¹` on
  `V`; `transport_apply` is its formula, and `finrank_invariants_transport` says that it has
  invariants of the same dimension.
- `commute_of_mem` and `exists_smul_of_minimal`: steps 3 and 4 above.
