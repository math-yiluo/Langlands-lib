# Twisting the character of a cyclic cover: the `ℓ`-adic Euler characteristic

The module `Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwist`, namespace
`Langlands.Henniart.Laumon`, states one proposition, `CyclicGaloisCoverLisseTwistStatement`, and
does not prove it. It concerns the rank-one lisse `ℓ`-adic sheaves defined by the characters of
a cyclic Galois cover of an open curve over a finite field, and says that the compact-support
Euler characteristic of such a sheaf does not change when its character is composed with an
automorphism of the group. It is derived from Weil's formula for the character of a finite group
of automorphisms of a curve on its `ℓ`-adic cohomology (Serre, *Local Fields*, VI §4,
Proposition 7, p. 106), the formula Raynaud uses in the proof of his Lemme 2 (Raynaud 1965, §4,
pp. 134–136).

## Notation

- `k` is a finite field, `X` an object of `Over (Spec k)` whose structure morphism is smooth of
  relative dimension `1` and proper, with `X.left` integral: a proper smooth integral curve over
  `k`. `K = X.left.functionField` is its function field, `K^sep = SeparableClosure K` and
  `Γ_K = Gal(K^sep/K)`.
- `ℓ` is a prime with `ringChar k ≠ ℓ`, and `ℚ̄_ℓ` is the coefficient field `PadicAlgCl ℓ` of
  weil-conjectures.
- `U` is a nonempty open of `X.left`, and `openOver X U` is `U` as a scheme over `k` (module
  `Langlands.Correspondence.Laumon.EulerPoincare`).
- `Q` is a finite cyclic group and `c : Scheme.GaloisCover (ULift Q) U` a finite étale Galois
  cover of `U` with group `Q` (weil-conjectures, `AlgebraicGeometry.Morphisms.EtaleTorsor`): a
  scheme `c.P`, a morphism `c.π : c.P ⟶ U` and automorphisms `c.smul g` of `c.P` over `U` that
  make `c.P` a `Q`-torsor over `U` in the étale topology. The group is lifted to the universe of
  the schemes by `ULift`. The total space `c.P` is assumed connected.
- `curveGenericPoint X.left U : Spec K ⟶ U` is the generic point of `U` (module
  `Langlands.Correspondence.Laumon.BoundaryMonodromy`), and the geometric generic point of `U` is
  its composite with `Spec K^sep ⟶ Spec K` (`Scheme.specAlgebraMap`).
- For a lisse `ℓ`-adic sheaf `L` on `U` (`ProEtale.LisseSheaf ℓ U`), `genericMonodromy X.left U ℓ L`
  (module `BoundaryMonodromy`) is the representation of `Γ_K` over `ℚ̄_ℓ` given by the pullback of
  `L` to the generic point of `U`, and `compactEulerCharacteristic k ℓ (openOver X U)
  (lisseComplex ℓ U L)` (module `EulerPoincare`) is
  `χ_c(U_k̄, L) = Σ_n (-1)^n dim H^n_c(U_k̄, L)`, computed for `L` placed in degree `0`.

## The statement

`CyclicGaloisCoverLisseTwistStatement` says: in the situation above, let
`x : Spec K^sep ⟶ c.P` be a point with `x ≫ c.π` equal to the geometric generic point of `U`,
and let `ψ : Γ_K →* Q` satisfy

`Spec.map σ⁻¹ ≫ x = x ≫ c.smul (ψ σ)` for every `σ ∈ Γ_K`,

the monodromy of the cover at `x`. Then for every character `θ : Q →* ℚ̄_ℓ^×` and every
automorphism `α : Q ≃* Q` there are lisse `ℓ`-adic sheaves `L` and `L'` on `U` and bases `b`, `b'`
of their generic monodromies, indexed by `Fin 1`, such that

1. `σ ∈ Γ_K` acts on the generic monodromy of `L` by the `1 × 1` matrix `θ (ψ σ)` in `b`;
2. `σ` acts on the generic monodromy of `L'` by the `1 × 1` matrix `θ (α (ψ σ))` in `b'`;
3. `χ_c(U_k̄, L) = χ_c(U_k̄, L')`.

The relation defining `ψ` makes it a homomorphism: since `Spec.map` reverses composition and
`c.smul (g * h) = c.smul h ≫ c.smul g`, the elements with this property for `σ` and `τ` multiply
to the one for `σ τ`. For a connected cover the point `x` determines `ψ`, because `Q` acts
freely on the points of `c.P` above the geometric generic point.

## Why the statement holds

Let `n` be the order of `Q`. The direct image of `ℚ̄_ℓ` along `c.π` is a lisse sheaf of rank `n`
with an action of `Q`; it is the sum, over the characters `χ` of `Q`, of rank-one lisse sheaves
`L_χ` on which `Q` acts through `χ`. The generic monodromy of `L_χ` is `χ ∘ ψ` or `χ⁻¹ ∘ ψ`,
according to the conventions for the actions, so in either case the sheaves `L` and `L'` can be
taken to be `L_χ` and `L_{χ ∘ α}` for one character `χ` (`θ` or `θ⁻¹`). Since
`H^*_c(U_k̄, π_* ℚ̄_ℓ) = H^*_c(c.P_k̄, ℚ̄_ℓ)`, the Euler characteristic `χ_c(U_k̄, L_χ)` is the
multiplicity

`⟨χ, h_c⟩ = n⁻¹ Σ_{g ∈ Q} χ(g)⁻¹ h_c(g)`

of `χ` in the alternating character `h_c = Σ_i (-1)^i Tr(g | H^i_c(c.P_k̄, ℚ̄_ℓ))` of `Q`.

`h_c` takes integer values. Let `P̄` be the smooth compactification of `c.P` (the normalization
of `X` in the function field of `c.P`, a proper smooth curve over `k`). By excision, `h_c` is the
alternating character of `Q` on `H^*(P̄_k̄, ℚ̄_ℓ)` minus the permutation character of `Q` on the
finite set of geometric points of `P̄ ∖ c.P`. The group `Q` permutes the geometric components
of `P̄_k̄`, so the first character is a sum of characters induced from the alternating
characters of the stabilizers `Q₀` of components `Y`; `Q₀` acts freely on the open dense part of
`Y` above `U`, hence faithfully on `Y`. Weil's formula (Serre, *Local Fields*, VI §4, Proposition 7,
p. 106) for the finite group `Q₀` of automorphisms of the projective smooth connected curve `Y`
over the algebraically closed field `k̄` says that its alternating character `h` on the `ℓ`-adic
cohomology of `Y` satisfies `h(s) = Σ_y i_y(s)` for `s ≠ 1`, a sum of multiplicities of fixed
points (a case of the Lefschetz fixed-point formula), and `h(1) = 2 - 2 g_Y`. So `h` and `h_c`
are integer-valued.

An automorphism `α` of the cyclic group `Q` is `g ↦ g^t` for an integer `t` prime to `n`. Let
`σ_t` be the automorphism of the field `ℚ(μ_n) ⊆ ℚ̄_ℓ` generated by the `n`-th roots of unity
with `σ_t(ζ) = ζ^t`. Then `χ(α g) = σ_t(χ(g))`, and because `h_c` is rational,
`⟨χ ∘ α, h_c⟩ = σ_t ⟨χ, h_c⟩`. The multiplicity `⟨χ, h_c⟩` is an integer, so `σ_t` fixes it and
`χ_c(U_k̄, L_χ) = χ_c(U_k̄, L_{χ ∘ α})`.

Raynaud proves his Lemme 2 (Raynaud 1965, §4, pp. 134–136) for a Galois cover `C′ → C` of a proper
smooth curve over an algebraically closed field, with group `G`, and the direct image of a
constant sheaf on `C′`; his formula (4), p. 136, is the identity of characters of `ℤ_ℓ[G]`-modules
given by Weil's formula for `C′ → C`, and he reduces it modulo `ℓ` by his remark (a), p. 135: two
`ℤ_ℓ[G]`-lattices with the same character have reductions with the same class in the Grothendieck
group. The statement here is the form of the same input needed for cyclic covers of an open curve.

## Choices in the formulation

- **Existential form.** The statement asserts that some lisse sheaves `L` and `L'` with the
  given generic monodromies have equal Euler characteristics; it does not assert this for all
  such sheaves. The existential form contains the existence of the rank-one sheaves `L_χ`, and
  it is what is needed to pass to finite coefficients: by the comparison of Euler
  characteristics of lattice reductions (`LatticeReductionEulerCharacteristicStatement`, module
  `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`), a finite locally constant sheaf of
  modules over a finite field of characteristic `ℓ` on which `Γ_K` acts through a reduction of
  `θ ∘ ψ` modulo `ℓ` has the compact-support Euler characteristic of `L`, and similarly for `L'`.
  The universal form would also
  need that a lisse sheaf on `U` is determined, up to an isomorphism preserving `χ_c`, by its
  generic monodromy.
- **The monodromy `ψ` is a hypothesis.** The statement quantifies over a point `x` above the
  geometric generic point and a homomorphism `ψ` satisfying the defining relation, instead of
  constructing `ψ` from `x`. This keeps the statement free of the construction of the
  monodromy of a torsor.
- **Proper `X`.** `X` is proper, so that `X` is a smooth compactification of `U`; this is the
  setting of Raynaud's Théorème 1 and of Weil's formula, which is a statement about projective
  curves.
- **Cyclic `Q`, connected `c.P`.** These are the hypotheses of the application, where the
  general case is reduced to cyclic covers through Artin's induction theorem (Raynaud 1965,
  pp. 136–137). For cyclic `Q` every automorphism is a power map, which is what the argument above
  uses.

## Sources

- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979: Chapter VI,
  §4, p. 105 (setting: a finite group of automorphisms of a projective smooth connected curve
  over an algebraically closed field), Proposition 7 and its proof, p. 106.
- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), §4: Lemme 2, p. 134; remark (a), p. 135;
  formula (4) and its reduction modulo `ℓ`, p. 136; the reduction to cyclic groups by Artin's
  induction theorem, pp. 136–137.
