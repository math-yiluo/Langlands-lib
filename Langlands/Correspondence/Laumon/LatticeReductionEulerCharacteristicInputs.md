# The Euler characteristic of a lattice reduction: uniqueness and existence

The module `Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`, namespace
`Langlands.Henniart.Laumon`, splits `LatticeReductionEulerCharacteristicStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`) into a uniqueness statement and an
existence statement, and states that the two imply it. It proves none of these propositions.

`LatticeReductionEulerCharacteristicStatement` says: let `X` be a smooth integral curve over a
finite field `k`, `ℓ ≠ char k` a prime, `U` a nonempty open of `X`, `F` a lisse `ℓ`-adic sheaf on
`U`, and `F₀` a finite locally constant étale sheaf of modules over a finite field `Λ` on `U`
which is a lattice reduction of `F` (`IsLatticeReduction Λ U ℓ F F₀`). Then
`χ_c(U_k̄, F₀) = χ_c(U_k̄, F)`. A lattice reduction is defined only at the generic point: the
Galois group `Γ_K` of the function field acts on the generic stalk of `F` by matrices `A g` over
the ring of integers `𝒪_E` of a finite extension `E` of `ℚ_ℓ`, and on the generic stalk of `F₀`
by their images `φ (A g)` under a ring homomorphism `φ : 𝒪_E → Λ`. The two statements of this
module separate the two halves of the argument for it:

1. a finite locally constant sheaf on a normal connected scheme is determined by its generic
   Galois module (uniqueness);
2. the reduction of a monodromy-stable lattice is the generic Galois module of some finite
   locally constant sheaf with the compact-support Euler characteristic of `F` (existence).

Given both, `F₀` is isomorphic to the sheaf of the second statement and has its Euler
characteristic.

Notation: `C` is an integral scheme with function field `K = K(C)`, `K^sep` the separable
closure `SeparableClosure K`, `Γ_K = Gal(K^sep/K)`, `U` a nonempty open of `C`, `ℓ` a prime,
`ℚ̄_ℓ` the coefficient field `PadicAlgCl ℓ` of weil-conjectures, `𝒪_E` the ring of integers
`PadicAlgCl.integers ℓ E` of an intermediate field `E` of `ℚ̄_ℓ / ℚ_ℓ`, and `Λ` a field in
`Type (u + 1)`. An étale sheaf of `Λ`-modules on `U` is a
`Sheaf (Scheme.smallEtaleTopology U) (ModuleCat Λ)`; it is finite locally constant when it
satisfies weil-conjectures's `Scheme.IsFiniteLocallyConstantSheaf` (locally constant with finitely
generated stalks). The generic Galois module `torsionGenericMonodromy Λ U G` of such a sheaf `G`
is the representation of `Γ_K` on its stalk at `Spec K^sep → U`, an object of `Rep Λ Γ_K`, and
`genericMonodromy C U ℓ F` is the representation of `Γ_K` on the generic stalk of a lisse sheaf
`F` (both are explained in `LisseTorsionModelInputs.md`).

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `FiniteLocallyConstantGenericIsoStatement` | on a nonempty open `U` with integrally closed local rings of an integral locally noetherian scheme, two finite locally constant sheaves of modules over a finite field with isomorphic generic Galois modules are isomorphic | SGA 1, Exposé V, §7, p. 115, Proposition 6.9, p. 113, and Proposition 8.2, p. 117; derived, see below |
| `LatticeReductionModelStatement` | on a nonempty open `U` of a smooth integral curve over a finite field, for a lisse sheaf `F`, a basis of its generic monodromy in which `Γ_K` acts by matrices `A g` over `𝒪_E`, and a ring homomorphism `φ : 𝒪_E → Λ` to a finite field, there is a finite locally constant sheaf `G` of `Λ`-modules with a basis of its generic Galois module in which `g` acts by `φ (A g)` and with `χ_c(U_k̄, G) = χ_c(U_k̄, F)` | derived, see below; Raynaud 1965, §4, p. 136, illustrates reduction modulo `ℓ` for constant coefficients on a proper Galois cover |
| `LatticeReductionEulerCharacteristicReductionStatement` | the two statements above imply `LatticeReductionEulerCharacteristicStatement` | derived, see below |

All three are `Prop`-valued definitions in one universe `u`, the universe of the schemes; the
coefficient fields `Λ` live in `Type (u + 1)`, as in `LatticeReductionEulerCharacteristicStatement`.
Neither input is a numbered statement of the sources.

### `FiniteLocallyConstantGenericIsoStatement`

Let `C` be a scheme with `IsIntegral C` and `IsLocallyNoetherian C`, `U` an open of `C` with
`Nonempty U`, such that the local ring `C.presheaf.stalk x` is integrally closed
(`IsIntegrallyClosed`) for every `x ∈ U`. Let `Λ` be a field with `Finite Λ`, and `G₁`, `G₂`
étale sheaves of `Λ`-modules on `U`, both finite locally constant. If the generic Galois modules
`torsionGenericMonodromy Λ U G₁` and `torsionGenericMonodromy Λ U G₂` are isomorphic in
`Rep Λ Γ_K`, then `G₁` and `G₂` are isomorphic sheaves: the conclusion is
`Nonempty (G₁ ≅ G₂)`.

Why it holds. The open `U` of the integral scheme `C` is irreducible, hence connected; it is
locally noetherian, and normal because its local rings are those of `C`. Choose a geometric
point `a` of `U` over the generic point. By SGA 1, Exposé V, §7 (p. 115), for a connected locally
noetherian scheme the fibre functor at `a` is an equivalence between the étale coverings of `U`
(finite étale `U`-schemes) and the finite sets with a continuous action of `π₁(U, a)`. A finite
locally constant sheaf of sets on `U` is the sheaf of sections of a finite étale `U`-scheme, by
étale descent of finite morphisms, and a finite locally constant sheaf of `Λ`-modules, with `Λ`
finite, is a `Λ`-module object among these; so these sheaves correspond to finite `Λ`-modules
with a continuous `Λ`-linear action of `π₁(U, a)`, the stalk at `a`. Since `U` is connected,
locally noetherian and normal, the homomorphism `π₁(Spec K, a) → π₁(U, a)` is surjective
(SGA 1, Exposé V, Proposition 8.2, p. 117), and `π₁(Spec K, a)` is the Galois group `Γ_K`
(Proposition 8.1, p. 117); the stalk at `Spec K^sep` and the stalk at an algebraic closure of
`K^sep` are the same set. By Proposition 6.9 (p. 113), surjectivity means that the pullback
functor from étale coverings of `U` to étale coverings of `Spec K` is fully faithful. Hence an
isomorphism of the generic Galois modules, which is `Γ_K`-equivariant and `Λ`-linear, is an
isomorphism of `π₁(U, a)`-modules, and comes from an isomorphism `G₁ ≅ G₂`.

The hypotheses `Finite Λ` and `IsLocallyNoetherian C` keep the statement in the setting of
SGA 1, where locally constant sheaves with finite stalks are classified by finite sets with an
action of the fundamental group. On a smooth curve over a field, the setting of
`LatticeReductionEulerCharacteristicStatement`, both hold for the open `U` and its coefficient
field `Λ`.

### `LatticeReductionModelStatement`

Let `k` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and `X : Over (Spec k)` a curve
with `SmoothOfRelativeDimension 1`, `LocallyOfFiniteType`, `IsSeparated`, `QuasiCompact` and
`IsIntegral`, the hypotheses of `LatticeReductionEulerCharacteristicStatement`; let `U` be a
nonempty open of `X` and `F` a lisse sheaf `ProEtale.LisseSheaf ℓ U`. Let `E` be an intermediate
field of `ℚ̄_ℓ / ℚ_ℓ` with `FiniteDimensional ℚ_[ℓ] E`, `n` a natural number,
`b : Module.Basis (Fin n) ℚ̄_ℓ (genericMonodromy X U ℓ F)`, and `A g ∈ M_n(𝒪_E)` for
`g ∈ Γ_K` such that the matrix `LinearMap.toMatrix b b` of `g` acting on the generic monodromy
is the image of `A g` under `𝒪_E → E → ℚ̄_ℓ`. Then for every field `Λ` with `Finite Λ` and every
ring homomorphism `φ : 𝒪_E → Λ` there is an étale sheaf `G` of `Λ`-modules on `U` such that

- `G` is finite locally constant;
- there is a basis `b₀ : Module.Basis (Fin n) Λ (torsionGenericMonodromy Λ U G)` in which every
  `g ∈ Γ_K` acts by the matrix `(A g).map φ`;
- `torsionCompactEulerCharacteristic Λ (openOver X U).hom G =
  compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`, that is
  `χ_c(U_k̄, G) = χ_c(U_k̄, F)` with `F` placed in degree `0`.

Here `torsionCompactEulerCharacteristic` is the alternating sum of the dimensions of the étale
compactly supported cohomology groups with finite coefficients of the pullback to `U_k̄`, and
`compactEulerCharacteristic` that of the compactly supported cohomology with `ℚ̄_ℓ`-coefficients
computed by the Weil realization (both in the module
`Langlands.Correspondence.Laumon.EulerPoincare`).

Why it holds. The `𝒪_E`-span `T` of the basis `b` is a lattice in the generic stalk of `F`,
stable under `Γ_K` because the matrices `A g` have entries in `𝒪_E`. The monodromy of the lisse
sheaf `F` is a continuous representation of the fundamental group `π₁(U)`, and its restriction
to `Γ_K` is the generic monodromy; as `U` is a normal connected scheme, `Γ_K → π₁(U)` is
surjective (SGA 1, Exposé V, Proposition 8.2, p. 117), so `T` is stable under `π₁(U)`, which acts
on it continuously for the `ℓ`-adic topology. Since `Λ` is finite, `φ` kills the maximal ideal
`𝔪_E` (its kernel is a nonzero prime ideal of the discrete valuation ring `𝒪_E`), so `π₁(U)` acts
on `T ⊗_{𝒪_E, φ} Λ` through the finite quotient by which it acts on `T / 𝔪_E T`; let `G` be the
corresponding finite locally constant sheaf, whose generic Galois module has the basis
`b₀ = (1 ⊗ b_i)` with matrices `φ (A g)`. The lattice `T` defines an `ℓ`-adic sheaf with
`𝒪_E`-coefficients on `U`. Its compactly supported cohomology `RΓ_c(U_k̄, T)` is a perfect
complex of `𝒪_E`-modules; `RΓ_c(U_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the compactly supported
cohomology of `F`, and `RΓ_c(U_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `G`. The Euler characteristic of a
perfect complex is unchanged by these two extensions of scalars, so
`χ_c(U_k̄, G) = χ_c(U_k̄, F)`. The comparison runs through `ℓ`-adic cohomology with integral
coefficients and derived coefficient change for compactly supported cohomology; on the
`ℚ̄_ℓ`-side it is a comparison with the Weil realization that `compactEulerCharacteristic`
uses. Raynaud (§4, p. 136) carries out reduction modulo `ℓ` in a special case, constant
coefficients on a proper Galois cover `C′ → C`: he obtains his formula (3) for `𝔽_ℓ` from the
character identity (4) between free `ℤ_ℓ[G]`-lattices. He does not state the general comparison.

The statement keeps the smooth-curve hypotheses of `LatticeReductionEulerCharacteristicStatement`;
normality of `U` is what makes the `Γ_K`-stable lattice `T` stable under `π₁(U)`.

### `LatticeReductionEulerCharacteristicReductionStatement`

`FiniteLocallyConstantGenericIsoStatement` and `LatticeReductionModelStatement` imply
`LatticeReductionEulerCharacteristicStatement`.

Why it holds. Let `F₀` be a finite locally constant lattice reduction of `F`, with the data `E`,
`φ`, `n`, `b`, `b₀` and `A` of `IsLatticeReduction Λ U ℓ F F₀`. `LatticeReductionModelStatement`,
applied to `E`, `b`, `A`, `Λ` and `φ`, gives a finite locally constant `G` with a basis `b₁` of
its generic Galois module in which `g` acts by `φ (A g)`, as `g` acts on the generic Galois
module of `F₀` in the basis `b₀`; the linear isomorphism sending `b₁` to `b₀` is then
`Γ_K`-equivariant, so the two generic Galois modules are isomorphic in `Rep Λ Γ_K`. The curve
`X` is locally noetherian, being locally of finite type over a field, and its local rings are
integrally closed, since `X` is smooth over a field; so `FiniteLocallyConstantGenericIsoStatement`
applies to `C = X` and the open `U`, and gives `G ≅ F₀`. Isomorphic sheaves have isomorphic
compactly supported cohomology groups, so
`χ_c(U_k̄, F₀) = χ_c(U_k̄, G) = χ_c(U_k̄, F)`.

## Declarations used

From the Library, all in the namespace `Langlands.Henniart.Laumon`:

- `LatticeReductionEulerCharacteristicStatement` and `torsionGenericMonodromy` (module
  `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`);
- `genericMonodromy` (module `Langlands.Correspondence.Laumon.BoundaryMonodromy`);
- `lisseComplex`, `compactEulerCharacteristic`, `openOver` and
  `torsionCompactEulerCharacteristic` (module `Langlands.Correspondence.Laumon.EulerPoincare`).

From weil-conjectures: `AlgebraicGeometry.ProEtale.LisseSheaf`, `PadicAlgCl`,
`PadicAlgCl.integers` and `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf`.

From Mathlib: `IsIntegral`, `IsLocallyNoetherian`, `IsIntegrallyClosed`,
`SmoothOfRelativeDimension`, `IntermediateField`, `SeparableClosure`, `Module.Basis`,
`LinearMap.toMatrix`, `Matrix.map` and `Rep`.

The module imports `Langlands.MathlibBase` and
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`, and sets the same local instance
options as `LisseTorsionModelInputs`.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer (1971); recomposed annotated edition, Documents Mathématiques 3, SMF
  (2003), arXiv:math/0206203v2, `sga1-arxiv-math-0206203v2`, file
  `/home/taskhub/pilot/literature/Grothendieck et al. - SGA 1, Revetements etales et groupe fondamental (recomposed edition, arXiv math-0206203v2).pdf`,
  SHA-256 `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`; in Exposé V,
  printed page = PDF page − 16. Used: Exposé V, Proposition 6.9, for an exact functor `H`
  between Galois categories the homomorphism of fundamental groups is surjective if and only if
  `H` is fully faithful, p. 113 (PDF p. 129); §7, for a connected locally noetherian scheme and a
  geometric point `a`, the fibre functor at `a` is an equivalence between étale coverings and
  finite sets with continuous `π₁(S, a)`-action, p. 115 (PDF p. 131); Proposition 8.1, the
  fundamental group of the spectrum of a field is its absolute Galois group, and
  Proposition 8.2, for a connected locally noetherian normal scheme `S` with function field `K`,
  `π₁(Spec K) → π₁(S)` is surjective, p. 117 (PDF p. 133).
- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`, file
  `/home/taskhub/pilot/literature/Raynaud - Caracteristique d'Euler-Poincare d'un faisceau et cohomologie des varietes abeliennes (Seminaire Bourbaki 286).pdf`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`; printed page = PDF
  page + 127. Used only as an illustration of reduction modulo `ℓ`: §4, formula (3) for constant
  coefficients on a proper Galois cover `C′ → C`, obtained for `𝔽_ℓ` from the character
  identity (4) between free `ℤ_ℓ[G]`-lattices, p. 136.

The arguments sketched under "Why it holds" are standard facts on the étale fundamental group
and on ℓ-adic cohomology, given to explain the statements; the module does not formalize them.

## Scope

The module states `FiniteLocallyConstantGenericIsoStatement`, `LatticeReductionModelStatement`
and `LatticeReductionEulerCharacteristicReductionStatement`, and proves none of them.
Compilation checks that the module elaborates and that the three statements are propositions.
It does not establish the mathematics asserted.
