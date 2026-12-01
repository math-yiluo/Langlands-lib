# Reduction of the finite-coefficient Euler characteristic formula to three inputs

`TorsionEulerPoincareFormulaStatement` in
[`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md) is the last clause of the
Grothendieck–Ogg–Shafarevich formula with finite coefficients: let `X` be a proper smooth
integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field whose
characteristic `ℓ` differs from the characteristic `p` of `k`, and `F` a finite locally constant
étale sheaf of `Λ`-modules on `U`; then

`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`,

the sum over the closed points of `X` outside `U`. This module follows Raynaud's proof
(M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286, 1965, §4, pp. 133–137) and splits it into five
steps (a)–(e). It states and proves (a) (`torsionCompletionSwanAdditivity`), takes (d) from
`Langlands.FiniteRep.modularArtinInduction` (in
[`ModularArtinInduction`](../../Representation/Finite/ModularArtinInduction.md)), and proves that
(b), (c) and (e), the three propositions stated in
[`TorsionEulerPoincareFormulaSteps`](TorsionEulerPoincareFormulaSteps.md), imply
`TorsionEulerPoincareFormulaStatement`
(`torsionEulerPoincareFormulaStatement_of_reductionInputs`). Neither module proves (b), (c) and
(e), so this module does not prove `TorsionEulerPoincareFormulaStatement` outright.

Raynaud works over an algebraically closed field with his formula (2) for constructible
sheaves on the whole curve; `TorsionEulerPoincareInputs` explains how the compact-support form
over a finite field above corresponds to it. The propositions (a), (b), (c) and (e) below are
stated in the compact-support form over a finite field, for finite locally constant sheaves on
an open subset. Their provenance is *derived*: each is a step of Raynaud's proof, restated in
this setting. Step (d) is the algebraic theorem the proof quotes. Of these, only (a) is defined
in this module.

## Notation

- `TorsionEulerPoincareFormulaHolds k X U Λ F` (in `TorsionEulerPoincareFormulaSteps`) is the
  formula above for one sheaf `F`: the conclusion of `TorsionEulerPoincareFormulaStatement`. It
  does not assume `Λ` finite or `F` finite locally constant.
- `torsionEulerPoincareDefect k X U Λ F` is the real number
  `χ_c(U_k̄, F) - rank(F) · χ_c(U_k̄, Λ) + Σ_{z ∉ U} deg(z) · sw_z(F)`; the formula holds for `F`
  exactly when the defect is `0` (`torsionEulerPoincareFormulaHolds_iff_defect_eq_zero`).
- A *Galois cover* of a scheme `V` with finite group `Q` is a
  `Scheme.GaloisCover (ULift Q) V` (weil-conjectures): a finite étale surjective `V`-scheme
  `c.P` with a simply transitive left action of `Q` over `V`. For a commutative ring `Λ`,
  `c.associatedModuleFunctorOver Λ` sends a representation `N` of `Q` over `Λ` to the sheaf of
  `Q`-equivariant locally constant sections of `c.P` with values in `N` (the sheafification of
  the presheaf of such sections). We call it the sheaf *attached* to `N`.
- `Rep.indFunctor Λ H.subtype` is induction `Ind_H^Q` of representations from a subgroup `H`.

## The five steps

### (a) `TorsionCompletionSwanAdditivityStatement` (proved)

Let `X`, `U`, `k` be as above, `Λ` a finite field with `ringChar Λ ≠ ringChar k`, and
`0 → F₁ → F₂ → F₃ → 0` a short exact sequence (a `ShortComplex` that is `ShortExact`) of finite
locally constant étale sheaves of `Λ`-modules on `U`. For every closed point `z` of `X` and every
`PointCompletionChoice` `c` at `z`,

`torsionCompletionSwan Λ F₂ c.datum = torsionCompletionSwan Λ F₁ c.datum + torsionCompletionSwan Λ F₃ c.datum`.

Source: Raynaud, §1, Proposition 1 (a), p. 131 (the Swan conductor `α^R(A)` is additive in `A`,
because the module `P_G` defining it is projective). In the present form: the local Galois
modules `M_i` of the `F_i` form a short exact sequence of finite `Λ`-modules; for `v > 0` the
upper ramification group `G^v` lies in the wild inertia group, a pro-`p`-group, so it acts on
each `M_i` through a finite `p`-group, whose order is invertible in `Λ`. Hence taking
`G^v`-invariants is exact on the sequence, and the integrands
`log_{|Λ|} (|M_i| / |M_i^{G^v}|) = dim M_i - dim M_i^{G^v}` of `torsionCompletionSwan` add up.
They are bounded, decreasing in `v` and zero for large `v`, so the integrals add up.

`torsionCompletionSwanAdditivity` proves (a): it is `torsionCompletionSwan_add_of_ringChar_ne` of
[`TorsionCompletionSwanAdditivity`](TorsionCompletionSwanAdditivity.md), which carries out this
argument for every completion datum at every place and needs only that `F₂` be a finite sheaf,
which finite local constancy includes.

### (b) `TorsionFinitePushforwardStatement` (stated in `TorsionEulerPoincareFormulaSteps`)

For a finite morphism `f : Y ⟶ X` of proper smooth integral curves over `k`, étale over a
nonempty open `U ⊆ X` with `f⁻¹(U)` nonempty, a finite field `Λ` with
`ringChar Λ ≠ ringChar k` and a finite locally constant sheaf `G` of `Λ`-modules on `f⁻¹(U)`:

`TorsionEulerPoincareFormulaHolds k Y (f⁻¹(U)) Λ G ↔ TorsionEulerPoincareFormulaHolds k X U Λ ((f|_U)_* G)`.

Source: Raynaud, §4, Lemme 1, pp. 133–134.

### (c) `GaloisCoverInductionStatement` (stated in `TorsionEulerPoincareFormulaSteps`)

For a Galois cover `c` of `U` with finite group `Q` and connected total space and a subgroup
`H ≤ Q`, there are a proper smooth integral curve `Y` over `k`, a finite morphism `f : Y ⟶ X`
étale over `U` with `f⁻¹(U)` nonempty, and a Galois cover `c'` of `f⁻¹(U)` with group `H` and
connected total space, such that for every commutative ring `Λ` and every representation `N` of
`H` over `Λ`, the sheaf attached by `c` to `Ind_H^Q N` is isomorphic to `(f|_U)_*` of the sheaf
attached by `c'` to `N`.

Source: Raynaud, §4, p. 137.

### (d) `Langlands.FiniteRep.ModularArtinInductionStatement` (proved)

Let `Λ` be a finite field of characteristic `ℓ`, `G` a finite group, and `f` a function from the
representations of `G` over `Λ` to `ℝ` such that `f(N₂) = f(N₁) + f(N₃)` for every short exact
sequence `0 → N₁ → N₂ → N₃ → 0` with `N₂` finite-dimensional. If `f(Ind_H^G N) = 0` for every
cyclic subgroup `H` of order prime to `ℓ` and every finite-dimensional representation `N` of
`H`, then `f(M) = 0` for every finite-dimensional representation `M` of `G`.

This is a derived refinement of Artin's induction theorem for modular representations
(J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
Springer, 1977, §17.2, Theorem 40, p. 140). Serre's theorem, and Raynaud's use of it (§4, p. 136,
citing Artin and Swan), induce from all cyclic subgroups; the condition that the order be prime
to `ℓ` is not in Serre's statement. Raynaud imposes it only afterwards: on p. 137 he passes to a
cyclic group acting simply and faithfully on the coefficient space, whose order is then prime to
`ℓ`. The module [`ModularArtinInduction`](../../Representation/Finite/ModularArtinInduction.md)
states the refinement, explains how it follows from the theorem for all cyclic subgroups, and
proves it (`Langlands.FiniteRep.modularArtinInduction`); the reduction uses it with `G : Type u`
and `Λ : Type (u + 1)`.

### (e) `TorsionPrimeToCharGaloisCoverStatement` (stated in `TorsionEulerPoincareFormulaSteps`)

For a finite field `Λ` with `ringChar Λ ≠ ringChar k`, a Galois cover `c` of `U` with finite
group `Q` of order not divisible by `ringChar Λ` and connected total space, and a finite
locally constant sheaf `F` of `Λ`-modules on `U` whose pullback to `c.P` is isomorphic to a
constant sheaf: `TorsionEulerPoincareFormulaHolds k X U Λ F`.

Source: Raynaud, §4, Lemme 2, pp. 134–136, and the last paragraph of the proof of Théorème 1,
p. 137.

## The reduction theorem

`torsionEulerPoincareFormulaStatement_of_reductionInputs`: (b), (c) and (e) imply
`TorsionEulerPoincareFormulaStatement`; it uses (a) through `torsionCompletionSwanAdditivity` and
(d) through `Langlands.FiniteRep.modularArtinInduction`.
`TorsionEulerPoincareFormulaReductionInputStatement` (in `TorsionEulerPoincareFormulaSteps`) is
the conjunction of the three inputs (b), (c) and (e), and
`torsionEulerPoincareFormulaStatement_of_reductionInputStatement` derives the formula statement
from it. This is the end of Raynaud's proof (§4, "Fin de la démonstration du théorème 1",
pp. 136–137), with two of its steps unnecessary here:

- Raynaud works with a constructible sheaf `A` on the complete curve `C`. Since both sides of his
  formula (2) are additive in `A` and (2) holds trivially for sheaves concentrated at finitely
  many points, he discards the punctual kernels and cokernels and reduces to sheaves of the form
  `i_* A_η`, the direct image of the generic stalk along `i : η → C`. The Lean reduction starts
  instead with a finite locally constant sheaf `F` on the open `U`; the passage from Raynaud's
  formula on `C` to the compact-support formula on `U` is through the extension by zero `j_! F`
  along `j : U → C`, as explained in
  [`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md), and is not part of this
  reduction.
- Raynaud reduces the coefficient ring to a field; here `Λ` is already a field.

## Auxiliary results

- `finrank_eq_add_of_shortExact`: in a short exact sequence `0 → V₁ → V₂ → V₃ → 0` of vector
  spaces with `V₂` finite-dimensional, `dim V₂ = dim V₁ + dim V₃`.
- `torsionCompactEulerCharacteristic_congr`, `torsionGenericRank_congr`,
  `torsionCompletionSwan_congr`, `torsionPointSwan_congr`: these invariants of a sheaf depend
  only on its isomorphism class; hence `torsionEulerPoincareFormulaHolds_congr`: the formula
  holds for `F` if and only if it holds for a sheaf isomorphic to `F`.
- `finsum_mem_setOf_add`: `∑ᶠ (a) (_ : p a), (f a + g a) = ∑ᶠ (a) (_ : p a), f a + ∑ᶠ (a) (_ : p a), g a`
  for real-valued `f`, `g` when `{a | p a}` is finite.
- `isFiniteLocallyConstantSheaf_constantSheaf`: a constant étale sheaf with finite value is
  finite locally constant.
- For a Galois cover `c` of a scheme `V` with finite group `P` and a commutative ring `Λ`:
  - `galoisCover_associatedModule_sheafFiber`: at a geometric point `Spec Ω ⟶ V` with `Ω`
    separably closed, the stalk of the attached sheaf is the underlying module of the
    representation, naturally in the representation;
  - `galoisCover_associatedModule_exact`: the attached-sheaf functor preserves finite limits
    and finite colimits;
  - `isFiniteLocallyConstantSheaf_associatedModule`: the sheaf attached to a representation
    with finite underlying module is finite locally constant.
- `torsionGenericRank_associatedModule`: for a Galois cover of `U`, the generic rank of the
  sheaf attached to `N` is `dim N`.
- `finite_setOf_finitePoints_not_mem`: only finitely many closed points of `X` lie outside `U`.
- `torsionEulerPoincareDefect_add`: for a short exact sequence of finite locally constant
  sheaves on `U` whose generic ranks add up, the defects add up.
- `torsionEulerPoincareDefect_associatedModule_add`: for a Galois cover `c` of `U`,
  the defect of the attached sheaf is additive on short exact sequences of representations with
  finite-dimensional middle term.

## Proofs

- `torsionCompletionSwanAdditivity`: `torsionCompletionSwan_add_of_ringChar_ne` applied to the
  completion datum `c.datum`; the instance `IsFiniteSheaf F₂` comes from
  `IsFiniteLocallyConstantSheaf F₂`.
- `finrank_eq_add_of_shortExact`: rank–nullity for `V₂ → V₃`, with kernel the image of the
  injective map `V₁ → V₂` and full range.
- The `_congr` lemmas: an isomorphism `F ≅ F'` induces isomorphisms of the compactly supported
  cohomology groups, of the stalks at the geometric generic point, and of the local Galois
  modules `torsionBoundaryModule` compatible with the Galois actions (an equivalence of their
  fixed-point sets for every `G^v`), so the dimensions and cardinalities in the definitions
  agree.
- `isFiniteLocallyConstantSheaf_constantSheaf`: a constant sheaf is locally constant, and its
  stalks are its value (`sheafFiberConstantSheafIso`), finitely generated since finite.
- `galoisCover_associatedModule_sheafFiber`: the point lifts through the finite étale cover
  `c.π` because `Ω` is separably closed (`Scheme.exists_fac_of_etale_of_isSepClosed`); the stalk
  at the lifted point is computed after pullback to `c.P`, where the attached sheaf becomes the
  constant sheaf on the underlying module (`associatedModuleFunctorOver_comparisons`), whose
  stalk is that module.
- `galoisCover_associatedModule_exact`: composed with the stalk functor at the geometric point
  over any point of `V`, the attached-sheaf functor is isomorphic to the forgetful functor from
  representations to modules, which preserves finite limits and colimits; the stalk functors at
  these points jointly reflect isomorphisms (`Scheme.jointlyReflectIsomorphisms_ulift_pointSmallEtale`),
  hence jointly reflect finite limits and colimits.
- `isFiniteLocallyConstantSheaf_associatedModule`: the pullback to `c.P` is a constant sheaf with
  finite value, hence finite locally constant, and finite local constancy descends along the
  étale surjection `c.π` (`Scheme.IsFiniteLocallyConstantSheaf.of_upperStar_of_etale`).
- `torsionGenericRank_associatedModule`: the stalk computation at the geometric generic point.
- `finite_setOf_finitePoints_not_mem`: `X` has dimension at most `1`, so the complement of a
  nonempty open is finite (`finite_compl_of_topologicalKrullDim_le_one`).
- `torsionEulerPoincareDefect_add`: finite locally constant sheaves are constructible, so the
  compact Euler characteristics add up (`torsionCompactEulerCharacteristic_add` in
  [`TorsionCompactEulerAdditivity`](TorsionCompactEulerAdditivity.md)); the Swan conductors add
  up at every point, by (a) (`torsionCompletionSwanAdditivity`) where a completion choice exists and trivially otherwise (both sides
  are `0`); the weighted Swan sums over the finitely many points outside `U` then add up.
- `torsionEulerPoincareDefect_associatedModule_add`: the attached-sheaf functor is exact, so it
  carries the sequence to a short exact sequence of finite locally constant sheaves; the generic
  ranks are the dimensions of the representations, which add up by
  `finrank_eq_add_of_shortExact`; apply `torsionEulerPoincareDefect_add`.
- `torsionEulerPoincareFormulaStatement_of_reductionInputs`. A connected Galois cover `c` of `U`
  with finite group `Q` makes `F` constant
  (`Scheme.IsFiniteLocallyConstantSheaf.exists_galoisCover_trivializing`), and `F` is isomorphic
  to the sheaf attached by `c` to a representation `M` of `Q`
  (`Scheme.GaloisCover.exists_finiteRing_module_descent`); `M` is finite-dimensional, since the
  pullback of the attached sheaf to `c.P` is the constant sheaf on `M` and a finite sheaf
  (`Scheme.finite_of_iso_constantSheaf`). Let `φ(N)` be the defect of the sheaf attached to a
  representation `N`. It is additive by `torsionEulerPoincareDefect_associatedModule_add`. For
  a cyclic subgroup `H` of order prime to `ℓ` and a finite-dimensional `N`, (c) gives `f` and
  `c'` with the sheaf attached to `Ind_H^Q N` isomorphic to `(f|_U)_* G`, `G` the sheaf
  attached by `c'` to `N`; `G` is finite locally constant and its pullback to `c'.P` is
  constant, so the formula holds for `G` by (e), for `(f|_U)_* G` by (b), and for the attached
  sheaf by `torsionEulerPoincareFormulaHolds_congr`; so `φ(Ind_H^Q N) = 0`. By (d)
  (`Langlands.FiniteRep.modularArtinInduction`), `φ(M) = 0`, and the formula holds for `F`.

`#print axioms torsionEulerPoincareFormulaStatement_of_reductionInputs` and
`#print axioms torsionEulerPoincareFormulaStatement_of_reductionInputStatement` list only
`propext`, `Classical.choice` and `Quot.sound`.
