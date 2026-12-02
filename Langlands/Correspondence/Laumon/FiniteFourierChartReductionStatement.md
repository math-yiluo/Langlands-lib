# Acyclicity on the finite chart from the specialization of constant families

The module `Langlands.Correspondence.Laumon.FiniteFourierChartReductionStatement` defines two
propositions. It states them and does not prove them. The first is the specialization property
of the constant family of the affine line over a trait, the case that Laumon's proof of
(2.3.2.1)(i) takes from SGA 4½. The second says that it implies
`FiniteFourierChartAcyclicityStatement` of `Langlands.Correspondence.Laumon.KernelAcyclicity`.

## Notation

As in `Langlands.Correspondence.Laumon.NearbySpecialization`: for a chart `f : Z ⟶ Spec A` and a
ring map `ι : A →+* endStrictRing κ`, `Z^nr = strictChart ι f` is the base change of `Z` to the
strict trait `Spec (endStrictRing κ)`, `i` is the inclusion of its geometric special fibre, `Ψ_f`
the nearby cycles formed with the separable closure of the generic field (`traitNearbyModel ι f`),
and `nearbySpecialization Λ f B : Li^*(B^nr) ⟶ Ψ_f(B)` the specialization map for a complex `B`
on `Z` with pullback `B^nr` to `Z^nr`. Here `A = endRing κ` and `ι = endStrictRingHom κ`.

For a finite field `κ`, `endRing κ` (in `Langlands.Correspondence.Laumon.Traits`) is the ring of
power series in `κ⟦t⟧` that lie in the separable closure of `κ(t)` in `κ((t))`, with the
constants `endConstantHom κ : κ → endRing κ`. `endStrictRing κ` is its integral closure in the
maximal unramified subextension of the separable closure of its fraction field, and
`endStrictRingHom κ` is the inclusion. The coefficients are `Λ = ℚ̄_ℓ`
(`Profinite.padicAlgClRingObj ℓ`), and `Dᵇc(X)⟦Λ⟧` is the category of bounded constructible
complexes on `X`. `affineLine k` is the affine line `𝔸¹_k`, the relative affine space on a
one-element index type over `Spec k`, with its structure morphism `affineLine k ↘ Spec k`. The module selects the derived categories of sheaves of `Λ`-modules exactly as
`Langlands.Correspondence.Laumon.KernelAcyclicity` does (the local instance
`HasDerivedCategory.ofIsGrothendieckAbelian`), so the derived inverse image `Lg^*` in the premise
is the one used for the chart kernel `finiteFourierChartKernel` there.

## The propositions

- `AffineLineConstantFamilySpecializationStatement`: let `k` be a finite field, `ℓ` a prime
  different from the characteristic of `k`, and `κ` a finite field with a `k`-algebra
  structure. Let `Z`, `g : Z ⟶ 𝔸¹_k` and `f : Z ⟶ Spec (endRing κ)` form a pullback square of
  the structure morphism `𝔸¹_k ⟶ Spec k` and of the map `Spec (endRing κ) ⟶ Spec k` given by
  the composite `k → κ → endRing κ`, so that `Z` is the constant family
  `𝔸¹_k ×_k Spec (endRing κ)` and `f` its projection to the end trait. Then for every
  `K ∈ Dᵇc(𝔸¹_k)⟦Λ⟧` the specialization map `nearbySpecialization Λ f (Lg^* K)` is an
  isomorphism.
- `FiniteFourierChartAcyclicityReductionStatement`:
  `AffineLineConstantFamilySpecializationStatement` implies
  `FiniteFourierChartAcyclicityStatement`, both in the same universe `u`.

## Provenance

Laumon (1987), Proposition (2.3.2.1)(i), printed p. 160, asserts that the vanishing cycles of
`pr^*(a_!K) ⊗ L(x.x')[1]` for the projection `D × A' → A'` vanish on `A × s̄'`. Its proof reads,
in full: since `L(x.x')` is lisse on `A × A'`, (i) follows from SGA 4½, *Th. finitude*, (2.16).
Throughout that exposé (printed p. 233) `S` is a noetherian scheme and the coefficient ring `A`
is left noetherian and torsion, killed by an integer invertible on `S`. With these conventions
the corollary (printed p. 243) states that for `S` the spectrum of a field, every `S`-scheme `X`
is universally locally acyclic relative to every `K ∈ D⁺(X, A)` (Définition 2.12, printed
p. 242). Local acyclicity of `X ×_k T → T` over a henselian trait `T` at the points of the
special fibre says exactly that the specialization map from the restriction to the special fibre
to the nearby cycles is an isomorphism there.

`AffineLineConstantFamilySpecializationStatement` is that consequence of Cor. 2.16, for `X` the
affine line over `k`, `T` the end trait of a finite extension of `k` and bounded constructible
`ℚ̄_ℓ`-complexes, in the Library's pro-étale formalism with condensed coefficients. The affine
line is the only case that Laumon's argument for (2.3.2.1)(i) uses. Cor. 2.16 itself is stated for
étale sheaves of modules over such a torsion ring `A`, so the proposition is a premise for the
Library's setting and is not contained in the cited source.

`FiniteFourierChartAcyclicityReductionStatement` is derived content. It records that Laumon's
argument for (2.3.2.1)(i) goes through with the premise in place of Cor. 2.16, as follows.

- Let `X₁ = (A × A') ×_{A'} S_a ⊆ (D × A') ×_{A'} S_a` be the affine part of the finite chart at
  the target trait `S_a = Spec (endRing κ)` of the branch `a`, an open subscheme. Its strict
  chart is the corresponding open of the strict chart of the finite chart, and its geometric
  special fibre is the open `finiteFourierAffineSpecialOpen` of the special fibre of the finite
  chart. Nearby cycles commute with restriction to an open, so the restriction of the vanishing cycles to
  `finiteFourierAffineSpecialOpen` is the cone of the specialization map of the chart
  `X₁ → S_a` for the restricted kernel, and it is zero exactly when that map is an isomorphism.
- On `A × A'` the Fourier kernel is `pr^*K ⊗ Lψ(xx')`, and the shifted kernel is its shift by
  `[1]`. Its restriction to `X₁` is `(Lg^*K ⊗ M)[1]`, where `g : X₁ → A` is the projection and `M`
  the pullback of the Artin–Schreier sheaf `Lψ(xx')`.
- The specialization map commutes with shifts, and tensoring with a dualizable complex preserves
  the invertibility of the specialization map (the twist by a dualizable object commutes with the
  nearby cycles). The Artin–Schreier sheaf is lisse of rank one, hence dualizable.
- `X₁` is the constant family `A ×_k S_a` of the source affine line `A = 𝔸¹_k` with its
  projections `g` and `X₁ → S_a`, where `S_a` lies over `k` through `k → κ → endRing κ`. So
  `AffineLineConstantFamilySpecializationStatement` gives that the specialization map for
  `Lg^*K` is an isomorphism.
