# The Euler characteristic of a lattice reduction, through the fundamental group

The module `Langlands.Correspondence.Laumon.LatticeReductionModelInputs`, namespace
`Langlands.Henniart.Laumon`, isolates the comparison of compact-support Euler characteristics
inside `LatticeReductionModelStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`), and states that
this comparison implies it. It proves neither of its two propositions.

`LatticeReductionModelStatement` says: for a lisse `ℓ`-adic sheaf `F` on a nonempty open `U` of
a smooth integral curve over a finite field `k`, a basis of its generic monodromy in which the
Galois group `Γ_K = Gal(K^sep/K)` of the function field acts by matrices `A g` over the ring of
integers `𝒪_E` of a finite extension `E` of `ℚ_ℓ`, and a ring homomorphism `φ : 𝒪_E → Λ` to a
finite field, there is a finite locally constant sheaf `G` of `Λ`-modules on `U` with a basis of
its generic Galois module in which `g` acts by `φ (A g)`, and with `χ_c(U_k̄, G) = χ_c(U_k̄, F)`.
Its proof has two parts of different nature:

1. the construction of `G` from the reduction of the lattice, through the fundamental group
   `π₁(U)` (its finite locally constant sheaves are its finite continuous representations);
2. the equality of the Euler characteristics, a comparison of the compactly supported cohomology
   of `F`, computed by the Weil realization, with the étale compactly supported cohomology with
   finite coefficients of `G`, through cohomology with `𝒪_E`-coefficients.

`MonodromyLatticeEulerCharacteristicStatement` is the second part, in the generality in which it
holds. It is stated with the fundamental group `π₁(Y, t)` at a geometric point rather than with
the Galois group of the function field. On a regular connected `Y` of finite type over `k`, the
setting in which weil-conjectures defines the monodromy of a lisse sheaf, both monodromies are
representations of the same étale fundamental group at any geometric point, and the hypothesis is
a statement about one representation and its reduction; the Galois group of the function field
sees `G` only through its generic stalk. (Regularity matters: on a general connected scheme a
lisse `ℓ`-adic sheaf of the pro-étale site need not have its monodromy factor through the étale
fundamental group.)
`LatticeReductionModelReductionStatement` says that this comparison implies
`LatticeReductionModelStatement`; its proof is the first part together with the passage between
`Γ_K` and `π₁(U)`.

Notation: `k` is a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, `ℚ̄_ℓ` the coefficient field
`PadicAlgCl ℓ` of weil-conjectures, `E` an intermediate field of `ℚ̄_ℓ / ℚ_ℓ` with
`FiniteDimensional ℚ_[ℓ] E`, `𝒪_E` its ring of integers `PadicAlgCl.integers ℓ E`, and `Λ` a
field with `Finite Λ` in `Type (u + 1)`. A scheme over `k` is an object `Y : Over (Spec k)`;
`k̄` is an algebraic closure of `k`. An étale sheaf of `Λ`-modules on `Y` is a
`Sheaf (Scheme.smallEtaleTopology Y) (ModuleCat Λ)`; it is finite locally constant when it
satisfies weil-conjectures's `Scheme.IsFiniteLocallyConstantSheaf`.

For a geometric point `t : Spec Ω̄ → Y`, with `Ω̄ = AlgebraicClosure Ω` for a field `Ω`:

- `Scheme.FiniteEtale.fiber t` is the fibre functor at `t` on finite étale `Y`-schemes
  (weil-conjectures). A fundamental group at `t` is a compact topological group `π` with an
  action on the fibres satisfying Mathlib's `PreGaloisCategory.IsFundamentalGroup`;
  `PreGaloisCategory.toAut` identifies it with the automorphism group of the fibre functor, the
  étale fundamental group `π₁(Y, t)` of SGA 1, Exposé V, §7. On a connected `Y` such a group
  exists in the universe of `Y` (weil-conjectures's
  `AlgebraicGeometry.Scheme.FiniteEtale.exists_isFundamentalGroup`).
- For a lisse sheaf `F` (`ProEtale.LisseSheaf ℓ Y`), `ProEtale.LisseMonodromy.StalkSpace t F` is
  its stalk `F_t`, a `ℚ̄_ℓ`-vector space, and `(universalLisseMonodromy ℓ Y Ω).rep t F` the
  representation of the automorphism group of the fibre functor on it by transport of stalks
  along paths (weil-conjectures, module `SixFunctors.ProEtale.Adic.LisseMonodromyExtension`;
  defined on connected regular noetherian `Y`).
- For a finite locally constant sheaf `G` of `Λ`-modules with `hG : IsFiniteLocallyConstantSheaf G`,
  `(Scheme.pointSmallEtale t).sheafFiber.obj G` is its stalk `G_t`, and
  `hG.galoisRep t π` the representation of `π` on it given by the action of `π` on the fibres of
  finite étale `Y`-schemes (weil-conjectures, module
  `EtaleCohomology.Purity.RealSheaves.LocalSystems`).

The Euler characteristics are those of the module `Langlands.Correspondence.Laumon.EulerPoincare`:
`compactEulerCharacteristic k ℓ Y K` is the alternating sum of the dimensions of the compactly
supported cohomology groups of `Y_k̄` with `ℚ̄_ℓ`-coefficients computed by the Weil realization,
and `torsionCompactEulerCharacteristic Λ Y.hom G` that of the étale compactly supported
cohomology groups of the pullback of `G` to `Y_k̄`; `lisseComplex ℓ Y F` is `F` placed in
degree `0`.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `MonodromyLatticeEulerCharacteristicStatement` | on a regular connected separated scheme `Y` of finite type over a finite field, if `π₁(Y, t)` acts on the stalk `F_t` of a lisse sheaf by matrices `A g` over `𝒪_E` and on the stalk `G_t` of a finite locally constant sheaf of `Λ`-modules by `φ (A g)`, then `χ_c(Y_k̄, G) = χ_c(Y_k̄, F)` | derived, see below |
| `LatticeReductionModelReductionStatement` | `MonodromyLatticeEulerCharacteristicStatement` implies `LatticeReductionModelStatement` | derived, see below; uses SGA 1, Exposé V, Proposition 8.2, p. 117 |

Both are `Prop`-valued definitions in one universe `u`, the universe of the schemes; the
coefficient fields `Λ` live in `Type (u + 1)`, as in `LatticeReductionModelStatement`. Neither is
a numbered statement of the sources.

### `MonodromyLatticeEulerCharacteristicStatement`

Let `Y : Over (Spec k)` with `LocallyOfFiniteType`, `QuasiCompact` and `IsSeparated` structure
morphism, and with `IsLocallyNoetherian`, `CompactSpace`, `QuasiSeparatedSpace`, `IsRegular` and
`ConnectedSpace` for `Y.left`. Let `F : ProEtale.LisseSheaf ℓ Y.left`, `Ω` a field in `Type u`,
`t : Spec (AlgebraicClosure Ω) ⟶ Y.left`, and `π : Type u` a compact topological group acting on
the fibres of `Scheme.FiniteEtale.fiber t` with `IsFundamentalGroup (fiber t) π`. Let `n` be a
natural number, `b : Module.Basis (Fin n) ℚ̄_ℓ (StalkSpace t F)` and
`A : π → Matrix (Fin n) (Fin n) 𝒪_E` such that for every `g ∈ π`

`LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y.left Ω).rep t F (toAut (fiber t) π g))`

is `A g` with its entries mapped by `𝒪_E → E → ℚ̄_ℓ`. Let `φ : 𝒪_E →+* Λ`, `G` an étale sheaf of
`Λ`-modules on `Y.left` with `hG : IsFiniteLocallyConstantSheaf G`, and
`b₀ : Module.Basis (Fin n) Λ G_t` such that `LinearMap.toMatrix b₀ b₀ (hG.galoisRep t π g)` is
`(A g).map φ` for every `g ∈ π`. Then

`torsionCompactEulerCharacteristic Λ Y.hom G = compactEulerCharacteristic k ℓ Y (lisseComplex ℓ Y.left F)`,

that is `χ_c(Y_k̄, G) = χ_c(Y_k̄, F)`.

Why it holds. The `𝒪_E`-span `T` of `b` is a lattice in `F_t` stable under `π`, because the
matrices `A g` have entries in `𝒪_E`; `π` acts on it continuously for the `ℓ`-adic topology, as
the monodromy of a lisse sheaf is continuous. The lattice `T` defines a lisse `ℓ`-adic sheaf with
`𝒪_E`-coefficients on `Y`, the inverse system of the finite locally constant sheaves of the
`π`-modules `T / 𝔪_E^m T`, whose rationalization is `F`. Since `Λ` is finite, the kernel of `φ`
is a nonzero prime ideal of the discrete valuation ring `𝒪_E`, its maximal ideal `𝔪_E`, and the
hypothesis on `b₀` says that `G_t ≅ T ⊗_{𝒪_E, φ} Λ` as `π`-modules; finite locally constant
sheaves on the connected scheme `Y` are determined by their stalks at `t` as `π₁(Y, t)`-modules
(SGA 1, Exposé V, §7, p. 115), so `G` is the reduction of this integral sheaf along `φ`. The
complex `RΓ_c(Y_k̄, T)` is a perfect complex of `𝒪_E`-modules;
`RΓ_c(Y_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the compactly supported cohomology of `F`, and
`RΓ_c(Y_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `G`, by the compatibility of compactly supported
cohomology with change of coefficients. The Euler characteristic of a perfect complex of
`𝒪_E`-modules is the alternating sum of the ranks of its terms, unchanged by both extensions of
scalars, so both sides equal it. On the `ℚ̄_ℓ`-side the comparison has to be made with the Weil
realization that `compactEulerCharacteristic` uses.

This is the argument sketched for `LatticeReductionModelStatement` in
`LatticeReductionEulerCharacteristicInputs.md`, which does not use that `Y` is a curve. Raynaud
1965, §4, carries out a reduction modulo `ℓ` of this kind in a special case, constant
coefficients on a proper Galois cover `C′ → C` of curves with group `G`: his formula (3),
displayed on p. 135, is deduced for `𝔽_ℓ` on p. 136 by reduction modulo `ℓ` from the relation (4)
between virtual characters of `ℤ_ℓ[G]`-modules that are finite free over `ℤ_ℓ`. The left side of
(4) is the alternating character of the `ℓ`-adic cohomology of `C′`; the right side is expressed
through the regular module `ℤ_ℓ[G]`, with coefficient `χ(C)`, and the induced Artin modules. He
does not state the general comparison.

Choice of the hypotheses. Regularity and connectedness of `Y` are the hypotheses under which
weil-conjectures defines `universalLisseMonodromy`; on a connected scheme the fundamental group
at `t` exists in the universe of `Y`. The coefficient-change argument above does not use the
dimension of `Y`: it applies whenever `F` and `G` come from a common lisse sheaf with
`𝒪_E`-coefficients. The group `π` is required to live in `Type u`, the universe of `Y`,
because `galoisRep` is defined for groups in that universe; the automorphism group of the fibre
functor lives in `Type (u + 1)`. The finiteness hypotheses `LocallyOfFiniteType`,
`QuasiCompact`, `IsSeparated`, `CompactSpace` and `QuasiSeparatedSpace` are those under which
the two Euler characteristics are defined.

### `LatticeReductionModelReductionStatement`

`MonodromyLatticeEulerCharacteristicStatement` implies `LatticeReductionModelStatement`.

Why it holds. Let `X`, `U`, `F`, `E`, `n`, `b`, `A`, `Λ` and `φ` be as in
`LatticeReductionModelStatement`, and `K` the function field of `X`. The open `U`, as a scheme
over `k` (`openOver X U`), is separated and of finite type; it is regular, as `X` is smooth over a
field, and connected, as `X` is integral and `U` nonempty. Let `t` be the geometric point
`Spec K̄ → Spec K → U` over the generic point of `U`, with `K̄` an algebraic closure of `K^sep`,
and `π` a fundamental group at `t`.

1. The Galois group `Γ_K` maps to `π₁(U, t)`: it acts on the geometric fibre at `t` of every
   finite étale `U`-scheme through its generic fibre. As `U` is normal and connected, this map is
   surjective (SGA 1, Exposé V, Proposition 8.2, p. 117; `Γ_K` is `π₁(Spec K)` by
   Proposition 8.1).
2. The generic monodromy `genericMonodromy X U ℓ F` is the stalk at `t` of the pullback of `F` to
   `Spec K`, and the action of `σ ∈ Γ_K` on it is the monodromy of `F` at `t` along the image of
   `σ`. Transporting `b` to a basis of `F_t`, every `g ∈ π` therefore acts by the matrix `A σ`
   of any `σ` above `g`; it does not depend on `σ`, because `𝒪_E → ℚ̄_ℓ` is injective. This
   defines `A' : π → M_n(𝒪_E)`, and `F` satisfies the hypothesis of
   `MonodromyLatticeEulerCharacteristicStatement` with `A'`.
3. Since `Λ` is finite, `φ` kills the maximal ideal of `𝒪_E`, and `g ↦ φ (A' g)` is a
   representation of `π` on `Λ^n`. Its kernel is open: it contains the set of `g` with
   `A' g ∈ 1 + ℓ M_n(𝒪_E)`, which is the set of `g` whose `ℚ̄_ℓ`-matrix lies in the open
   neighbourhood `1 + ℓ M_n(𝒪_{ℚ̄_ℓ})` of the identity, and the monodromy of a lisse sheaf is
   continuous. So it factors through a finite quotient of `π`; let `G` be the
   corresponding finite locally constant sheaf of `Λ`-modules on `U`, with the basis `b₀` of
   `G_t` in which `g` acts by `φ (A' g)`. `MonodromyLatticeEulerCharacteristicStatement` gives
   `χ_c(U_k̄, G) = χ_c(U_k̄, F)`.
4. The generic Galois module `torsionGenericMonodromy Λ U G` is the stalk of `G` at the point
   `Spec K^sep → U`, which is the stalk `G_t` (as `K̄` is purely inseparable over the separably
   closed field `K^sep`, the étale neighbourhoods of `t` and of `Spec K^sep → U` are the same),
   with `σ ∈ Γ_K` acting as its image in `π`. In the basis
   corresponding to `b₀`, `σ` acts by `φ (A' g) = φ (A σ)` for `g` its image, the second
   conclusion of `LatticeReductionModelStatement`.

## Declarations used

From the Library, all in the namespace `Langlands.Henniart.Laumon`:

- `LatticeReductionModelStatement` (module
  `Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`);
- `lisseComplex`, `compactEulerCharacteristic` and `torsionCompactEulerCharacteristic` (module
  `Langlands.Correspondence.Laumon.EulerPoincare`).

From weil-conjectures: `AlgebraicGeometry.ProEtale.LisseSheaf`,
`AlgebraicGeometry.ProEtale.LisseMonodromy.StalkSpace`,
`AlgebraicGeometry.ProEtale.LisseMonodromy.rep`,
`AlgebraicGeometry.ProEtale.universalLisseMonodromy`,
`AlgebraicGeometry.Scheme.FiniteEtale.fiber`, `AlgebraicGeometry.Scheme.pointSmallEtale`,
`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf`,
`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.galoisRep`, `PadicAlgCl` and
`PadicAlgCl.integers`.

From Mathlib: `CategoryTheory.PreGaloisCategory.IsFundamentalGroup`,
`CategoryTheory.PreGaloisCategory.toAut`, `IsRegular`, `IsLocallyNoetherian`, `IsSeparated`,
`LocallyOfFiniteType`, `QuasiCompact`, `IntermediateField`, `AlgebraicClosure`, `Module.Basis`,
`LinearMap.toMatrix` and `Matrix.map`.

The module imports `Langlands.MathlibBase`,
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs` and the
weil-conjectures modules `WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExtension`
(for `universalLisseMonodromy`) and `WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems`
(for `galoisRep`), and sets the same local instance options as
`LatticeReductionEulerCharacteristicInputs`.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer (1971); recomposed annotated edition, Documents Mathématiques 3, SMF
  (2003), arXiv:math/0206203v2, `sga1-arxiv-math-0206203v2`, file
  `/home/taskhub/pilot/literature/Grothendieck et al. - SGA 1, Revetements etales et groupe fondamental (recomposed edition, arXiv math-0206203v2).pdf`,
  SHA-256 `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`; in Exposé V,
  printed page = PDF page − 16. Used: §7, for a connected locally noetherian scheme and a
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
  coefficients on a proper Galois cover `C′ → C` with group `G`, displayed on p. 135 (PDF p. 8),
  and its deduction for `𝔽_ℓ` on p. 136 (PDF p. 9) by reduction modulo `ℓ` from formula (4), a
  relation between virtual characters of `ℤ_ℓ[G]`-modules finite free over `ℤ_ℓ`.

The arguments sketched under "Why it holds" are standard facts on the étale fundamental group
and on `ℓ`-adic cohomology, given to explain the statements; the module does not formalize them.

## Scope

The module states `MonodromyLatticeEulerCharacteristicStatement` and
`LatticeReductionModelReductionStatement`, and proves neither of them. Compilation checks that
the module elaborates and that the two statements are propositions. It does not establish the
mathematics asserted.
