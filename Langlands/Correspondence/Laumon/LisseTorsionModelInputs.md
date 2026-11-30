# Lattice reductions of lisse ℓ-adic sheaves on a curve

The module `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`, namespace
`Langlands.Henniart.Laumon`, splits `LisseTorsionModelStatement` (module
`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`) into four inputs about the reduction
of a monodromy-stable lattice. It defines two objects, states the four inputs, and states that
they imply `LisseTorsionModelStatement`. It proves none of these propositions.

`LisseTorsionModelStatement` asks, for a lisse `ℓ`-adic sheaf `F` on a nonempty open `U` of a
smooth integral curve `X` over a finite field `k` with `ℓ ≠ char k`, for a finite locally
constant sheaf `F₀` of modules over a finite field `Λ` of characteristic `ℓ` with the rank, the
compact-support Euler characteristic and the Swan conductors of `F`. It also asks that the
constant sheaf `Λ_U` has the compact-support Euler characteristic of `ℚ̄_ℓ`. The model on the
open `U` used here is the stable-lattice construction: `F₀` is the reduction modulo the maximal
ideal of a lattice stable under the monodromy of `F`. This module makes "`F₀` is such a
reduction" precise at the generic point of `U` and isolates the four facts about it that the
statement needs. In the sources, Raynaud 1965, §4, remark (a), p. 135, compares the
Grothendieck classes of the reductions modulo `ℓ` of two free `ℤ_ℓ[G]`-lattices with the same
rational character, for a finite group `G`; Laumon 1987, Théorème (2.2.1.2), p. 156, is the
downstream `ℓ`-adic Euler–Poincaré formula, whose reduction in the Library uses the model.

Notation: `C` is an integral scheme with function field `K = K(C)`, `K^sep` the separable
closure `SeparableClosure K`, `Γ_K = Gal(K^sep/K)`, `U` a nonempty open of `C`, `ℓ` a prime,
`ℚ̄_ℓ` the coefficient field `PadicAlgCl ℓ` of weil-conjectures, `F` a lisse sheaf
`AlgebraicGeometry.ProEtale.LisseSheaf ℓ U`, `Λ` a field in `Type (u + 1)` and `F₀` an étale
sheaf of `Λ`-modules on `U`, a `Sheaf (Scheme.smallEtaleTopology U) (ModuleCat Λ)`.

## The definitions

| Declaration | Content | Source |
| --- | --- | --- |
| `torsionGenericMonodromy Λ U F₀` | the `Λ`-linear representation of `Γ_K` on the fibre of the pullback of `F₀` to `Spec K` at the geometric point `Spec K^sep` | the fibre functor of Laumon 1987, Remarque (2.1.2.1), p. 152, at the generic point of `U` and with finite coefficients |
| `IsLatticeReduction Λ U ℓ F F₀` | in suitable bases, `Γ_K` acts on the generic stalk of `F` by matrices `A g` over the ring of integers `𝒪_E` of a finite extension `E` of `ℚ_ℓ` in `ℚ̄_ℓ`, and on that of `F₀` by their images `φ (A g)` under a ring homomorphism `φ : 𝒪_E → Λ` | derived; Laumon 1987, (2.1.2), p. 152, for the local description of `ℓ`-adic representations; Raynaud 1965, §4, remark (a), p. 135, for lattices of a finite group |

**`torsionGenericMonodromy`.** The point `curveGenericPoint C U : Spec K → U` (module
`Langlands.Correspondence.Laumon.BoundaryMonodromy`) is the generic point of `U`. The étale
pullback `Etale.upperStar` of `F₀` along it is a sheaf on the small étale site of `Spec K`. Its
fibre at weil-conjectures's Galois point `Scheme.galoisPoint K K^sep`, with the action of `Γ_K`
by transport of structure `Scheme.galoisPointAct`, is a representation of `Γ_K` over `Λ`; the
functor `Langlands.Sheaf.PointActionModules.sheafFiberRep` makes it an object of `Rep Λ Γ_K`.
As a `Λ`-module it is the stalk of `F₀` at the geometric generic point
`curveGeometricGenericPoint U : Spec K^sep → U`, whose dimension is `torsionGenericRank Λ U F₀`
(module `Langlands.Correspondence.Laumon.EulerPoincare`).

**`IsLatticeReduction`.** It holds when there are

- an intermediate field `E` of `ℚ̄_ℓ / ℚ_ℓ`, finite-dimensional over `ℚ_ℓ`;
- a ring homomorphism `φ : 𝒪_E → Λ`, where `𝒪_E` is weil-conjectures's
  `PadicAlgCl.integers ℓ E`;
- a natural number `n`, a basis `b : Fin n → genericMonodromy C U ℓ F` over `ℚ̄_ℓ` and a basis
  `b₀ : Fin n → torsionGenericMonodromy Λ U F₀` over `Λ`;
- matrices `A g ∈ M_n(𝒪_E)` for `g ∈ Γ_K`,

such that for every `g ∈ Γ_K` the matrix of `g` acting on `genericMonodromy C U ℓ F` in the basis
`b` is the image of `A g` in `M_n(ℚ̄_ℓ)`, and the matrix of `g` acting on
`torsionGenericMonodromy Λ U F₀` in the basis `b₀` is `φ (A g)`, the entrywise image under `φ`.
Here `genericMonodromy C U ℓ F` (module `Langlands.Correspondence.Laumon.BoundaryMonodromy`) is
the monodromy representation of `Γ_K` on the stalk of `F` at the geometric generic point
`Spec (algebraic closure of K^sep) → U`. Both representations act through the transport of
structure along `Spec σ`, so the matrices compare the same group elements.

Equivalently, the `𝒪_E`-span `T` of `b` is a lattice stable under the generic monodromy of `F`,
and the generic Galois module of `F₀` is `T ⊗_{𝒪_E, φ} Λ`. The condition is stated with
matrices because then it needs only the two representations already in the Library and no
integral structure on the sheaf `F`. The homomorphism `φ` is any ring homomorphism, not only
the reduction `𝒪_E → 𝒪_E/𝔪_E`, so that every finite field `Λ` of characteristic `ℓ` occurs,
as the constant clause of `LisseTorsionModelStatement` requires. When `Λ` is finite, `φ`
factors through the residue field of `𝒪_E`: the kernel of `φ` is a prime ideal of the
discrete valuation ring `𝒪_E` and is not zero, since `𝒪_E` is infinite.

Laumon works on a henselian trait `T` with generic point `η` and Galois group `G` ((2.1.1),
p. 151). His `G`-modules are finite-dimensional `ℚ̄_ℓ`-representations of `G`, continuous and
defined over a finite extension of `ℚ_ℓ` ((2.1.2), p. 152), and the fibre functor at `η̄`
identifies `ℚ̄_ℓ`-sheaves on `η` with `G`-modules (Remarque (2.1.2.1), p. 152). The same
description holds for lisse sheaves on `U` and representations of its fundamental group, which
`torsionGenericMonodromy` and `genericMonodromy` restrict to `Γ_K`. For a finite group `G`,
Raynaud notes that two free `ℤ_ℓ[G]`-lattices with the same rational character have reductions
modulo `ℓ` with the same class in the Grothendieck group of `𝔽_ℓ[G]` (§4, remark (a), p. 135).

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `LisseLatticeReductionStatement` | every lisse sheaf on `U` has a finite locally constant lattice reduction over a finite field of characteristic `ℓ`; and for every finite field `Λ` of characteristic `ℓ` the constant sheaf `Λ_U` is finite locally constant and a lattice reduction of the constant lisse sheaf `ℚ̄_ℓ` | derived, see below; the local case of the description is Laumon 1987, (2.1.2) and Remarque (2.1.2.1), p. 152 |
| `LatticeReductionRankStatement` | a lattice reduction has the rank of the sheaf: `torsionGenericRank Λ U F₀ = lisseRank ℓ U F` | derived, see below |
| `LatticeReductionSwanStatement` | a lattice reduction over a finite field has the Swan conductors of the sheaf: `torsionCompletionSwan Λ F₀ D = completionSwan U ℓ F D` for every completion datum `D` | Laumon 1987, Lemme (2.1.2.2) and (2.1.2.5), p. 152; derived, see below |
| `LatticeReductionEulerCharacteristicStatement` | a finite locally constant lattice reduction has the compact-support Euler characteristic of the sheaf: `χ_c(U_k̄, F₀) = χ_c(U_k̄, F)` | derived, see below; Raynaud 1965, §4, p. 136, treats the special case of constant coefficients on a proper Galois cover |
| `LisseTorsionModelReductionStatement` | the four statements above imply `LisseTorsionModelStatement` | derived, see below |

All five are `Prop`-valued definitions in one universe `u`, the universe of the schemes; the
coefficient fields `Λ` live in `Type (u + 1)`, as in `LisseTorsionModelStatement`. None of the
four inputs is a numbered statement of the sources. They are the steps of the stable-lattice
construction of the model used here. `LisseTorsionModelStatement` itself is an input of the
reduction, in the module `Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`, of Laumon's
ℓ-adic formula (Théorème (2.2.1.2), p. 156) to Raynaud's finite coefficient formula (§3,
Théorème 1, p. 133).

### `LisseLatticeReductionStatement`

Let `k` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and `X : Over (Spec k)` a curve with
`SmoothOfRelativeDimension 1`, `LocallyOfFiniteType`, `IsSeparated`, `QuasiCompact` and
`IsIntegral`, the hypotheses of `LisseTorsionModelStatement`; let `U` be a nonempty open of `X`.

1. For every lisse sheaf `F` on `U` there are a finite field `Λ` with `ringChar Λ = ℓ` and a sheaf
   `F₀` of `Λ`-modules on the small étale site of `U` that is finite locally constant
   (`Scheme.IsFiniteLocallyConstantSheaf`) and satisfies `IsLatticeReduction Λ U ℓ F F₀`.
2. For every finite field `Λ` with `ringChar Λ = ℓ`, the constant sheaf `constantTorsionSheaf Λ U`
   is finite locally constant and a lattice reduction of the constant lisse sheaf
   `AlgebraicGeometry.ProEtale.LisseSheaf.unit ℓ`.

Why it holds. The monodromy of `F` is a continuous representation of the fundamental group of
`U` on a finite-dimensional `ℚ̄_ℓ`-vector space, defined over a finite extension `E` of `ℚ_ℓ`.
The fundamental group is compact, so it stabilizes an `𝒪_E`-lattice `T`. Its reduction
`T/𝔪_E T` is a continuous representation on a finite vector space over `Λ = 𝒪_E/𝔪_E`, hence the
generic Galois module of a finite locally constant sheaf on the normal connected scheme `U`;
with `φ` the reduction map, that sheaf is a lattice reduction. In the second clause both
representations are trivial of dimension `1`: take `E = ℚ_ℓ`, `n = 1`, `A g = 1` and `φ` the
composite `ℤ_ℓ → 𝔽_ℓ → Λ`.

### `LatticeReductionRankStatement`

For an integral scheme `C`, a nonempty open `U`, a prime `ℓ`, a field `Λ`, a lisse sheaf `F` on
`U` and an étale sheaf `F₀` of `Λ`-modules on `U` with `IsLatticeReduction Λ U ℓ F F₀`,
`torsionGenericRank Λ U F₀ = lisseRank ℓ U F`.

Why it holds. Both bases of `IsLatticeReduction` have `n` elements. The generic Galois module of
`F₀` is the stalk of `F₀` at `Spec K^sep → U`, whose dimension is `torsionGenericRank`. The
generic monodromy of `F` is the stalk of `F` at a geometric point over the generic point of
`U`, and `lisseRank` is the dimension of the stalk at another such point (`genericStalk`); the
stalks of an `ℓ`-adic sheaf at two geometric points over the same point are isomorphic.

### `LatticeReductionSwanStatement`

For an integral scheme `C`, nonempty opens `U` and `W`, an ideal `Q` of the integral closure of
`Γ(C, W)` in `K^sep`, a completion datum `D : PlaceCompletionDatum C W Q` and a prime `ℓ` with
`(ℓ : K) ≠ 0`: for every finite field `Λ`, lisse sheaf `F` on `U` and étale sheaf `F₀` of
`Λ`-modules on `U` with `IsLatticeReduction Λ U ℓ F F₀`,
`torsionCompletionSwan Λ F₀ D = completionSwan U ℓ F D`.

Why it holds. The local Galois module of `F₀` at `Q` (`torsionBoundaryModule`) and the local
monodromy of `F` at `Q` (`boundaryMonodromy`) are the restrictions of the generic ones to the
decomposition group `Gal(K^sep/K_Q)`. Since `Λ` is finite, `φ` kills `𝔪_E`, so `Λ` has
characteristic `ℓ`. The datum `D` embeds `K_Q` into `κ((t))` for a finite field `κ`, so the
characteristic `p` of `κ` is that of `K`, and `p ≠ ℓ`. For `v > 0` the upper ramification group
`G^v` of `κ((t))`, acting through the isomorphism of `D`, lies in the wild inertia group `P`, a
pro-`p` group, which acts through a finite quotient (Laumon 1987, Lemme (2.1.2.2), p. 152); so
`G^v` acts on the lattice `T` through a finite `p`-group `H`. The average
`e = |H|⁻¹ Σ_{h ∈ H} h` is an idempotent matrix over `𝒪_E` whose images over `ℚ̄_ℓ` and over
`Λ` are projections onto the `G^v`-invariants, so the invariants of `F` and of `F₀` have the same
dimension. Laumon's Swan conductor `s(V) = Σ_λ λ · dim V_λ` ((2.1.2.5), p. 152), which
`completionSwan` computes through `ladicSwan`, equals `∫_0^∞ codim V^{G^v} dv`, because
`V^{G^v} = ⊕_{λ < v} V_λ` for `v > 0`. `torsionCompletionSwan` is the same integral for the
local Galois module of `F₀`. So the two integrands agree for every `v > 0`.

### `LatticeReductionEulerCharacteristicStatement`

With `k`, `ℓ`, `X` and `U` as in `LisseLatticeReductionStatement`: for every finite field `Λ`,
lisse sheaf `F` on `U` and finite locally constant sheaf `F₀` of `Λ`-modules on `U` with
`IsLatticeReduction Λ U ℓ F F₀`,
`torsionCompactEulerCharacteristic Λ (openOver X U).hom F₀ =
compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`, that is
`χ_c(U_k̄, F₀) = χ_c(U_k̄, F)` with `F` placed in degree `0`.

Why it holds. On the normal connected scheme `U` a finite locally constant sheaf is determined by
its generic Galois module, so `F₀` is the sheaf `T ⊗_{𝒪_E, φ} Λ` of the lattice `T`. The complex
`RΓ_c(U_k̄, T)` is a perfect complex of `𝒪_E`-modules; `RΓ_c(U_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the
compactly supported cohomology of `F` and `RΓ_c(U_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `F₀`. So both
Euler characteristics are the Euler characteristic of the perfect complex. This general lattice
comparison uses perfectness and derived coefficient change for compactly supported cohomology,
with the ℓ-adic side computed by Weil realization. Raynaud (§4, p. 136) illustrates reduction
modulo `ℓ` in a special case, constant coefficients on a proper Galois cover `C′ → C`: he
obtains his formula (3) for `𝔽_ℓ` from the character identity (4) between free
`ℤ_ℓ[G]`-lattices, using remark (a).

### `LisseTorsionModelReductionStatement`

`LisseLatticeReductionStatement`, `LatticeReductionRankStatement`, `LatticeReductionSwanStatement`
and `LatticeReductionEulerCharacteristicStatement` imply `LisseTorsionModelStatement`.

Why it holds. For the first clause of `LisseTorsionModelStatement`, take the finite locally
constant lattice reduction `F₀` of `F` given by the first clause of
`LisseLatticeReductionStatement`. The rank and Euler characteristic inputs give its rank and
`χ_c`. The Swan input applies to every `PointCompletionChoice`, with its open, its ideal and its
completion datum, because `ℓ ≠ char k` is nonzero in the function field of `X`, a `k`-algebra.
For the second clause, the second clause of `LisseLatticeReductionStatement` makes `Λ_U` a finite
locally constant lattice reduction of `ℚ̄_ℓ`, and the Euler characteristic input gives
`χ_c(U_k̄, Λ_U) = χ_c(U_k̄, ℚ̄_ℓ placed in degree 0)`. The constant lisse sheaf placed in degree
`0` is isomorphic to the monoidal unit `𝟙_` of `Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧`, and
isomorphic complexes have the same `compactEulerCharacteristic`.

## Declarations used

From the Library, all in the namespace `Langlands.Henniart.Laumon` unless stated otherwise:

- `LisseTorsionModelStatement` (module `Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`);
- `lisseRank`, `lisseComplex`, `completionSwan`, `PlaceCompletionDatum`,
  `compactEulerCharacteristic`, `openOver`, `torsionGenericRank`, `torsionCompletionSwan`,
  `torsionCompactEulerCharacteristic` and `constantTorsionSheaf` (module
  `Langlands.Correspondence.Laumon.EulerPoincare`);
- `curveGenericPoint` and `genericMonodromy` (module
  `Langlands.Correspondence.Laumon.BoundaryMonodromy`);
- `Langlands.Sheaf.PointActionModules.sheafFiberRep` (module
  `Langlands.Sheaf.PointActionModules`).

From weil-conjectures: `AlgebraicGeometry.ProEtale.LisseSheaf` and its `unit`, `PadicAlgCl` and
`PadicAlgCl.integers`, `AlgebraicGeometry.Etale.upperStar`, `AlgebraicGeometry.Scheme.galoisPoint`,
`AlgebraicGeometry.Scheme.galoisPointAct` and `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf`.

From Mathlib: `Module.Basis`, `LinearMap.toMatrix`, `Matrix.map`, `IntermediateField`,
`SeparableClosure` and `Rep`.

The module imports `Langlands.MathlibBase`,
`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs` and
`Langlands.Sheaf.PointActionModules`, and sets the same local instance options as
`AdicEulerPoincareInputs`.

## Sources

- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
  conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, file
  `/home/taskhub/central-library/Laumon--Transformation de Fourier, constantes d'equations fonctionnelles et conjecture de Weil--1987.pdf`,
  SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`; printed page =
  PDF page + 129. Used: (2.1.1), the henselian trait, its Galois group `G`, the wild inertia
  `P` and the upper ramification filtration, p. 151; (2.1.2), the `G`-modules as
  `ℚ̄_ℓ`-representations defined over a finite extension of `ℚ_ℓ`; Remarque (2.1.2.1), the
  fibre functor at `η̄`; Lemme (2.1.2.2), `P` acts through a finite quotient; (2.1.2.5), the Swan
  conductor `s(V) = Σ_λ λ · r(V_λ)`; all p. 152. Théorème (2.2.1.2), the ℓ-adic Grothendieck–Ogg–Shafarevich
  formula, p. 156.
- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`, file
  `/home/taskhub/pilot/literature/Raynaud - Caracteristique d'Euler-Poincare d'un faisceau et cohomologie des varietes abeliennes (Seminaire Bourbaki 286).pdf`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`; printed page = PDF
  page + 127. Used: §3, Théorème 1, the formula with finite coefficients, p. 133; §4, remark (a),
  two free `ℤ_ℓ[G]`-lattices of a finite group `G` with the same rational character have
  reductions modulo `ℓ` with the same class in the Grothendieck group of `𝔽_ℓ[G]`, p. 135;
  formula (3) for constant coefficients on a proper Galois cover `C′ → C`, obtained for
  `A′ = 𝔽_ℓ` from the character identity (4) by reduction modulo `ℓ`, p. 136, cited only as an
  illustration of reduction modulo `ℓ`.

The arguments sketched under "Why it holds" are standard facts on ℓ-adic representations and
ℓ-adic cohomology of curves, given to explain the statements; the module does not formalize them.

## Scope

The module defines `torsionGenericMonodromy` and `IsLatticeReduction`, states the four inputs
and `LisseTorsionModelReductionStatement`, and proves none of them. Compilation checks that the
module elaborates and that the five statements are propositions. It does not establish the
mathematics asserted.
