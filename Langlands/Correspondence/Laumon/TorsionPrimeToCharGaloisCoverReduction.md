# The prime-to-ℓ Euler characteristic formula from four inputs

`Langlands/Correspondence/Laumon/TorsionPrimeToCharGaloisCoverReduction.lean`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`TorsionPrimeToCharGaloisCoverStatement` adapts to compact supports over a finite field the
scalar formula that Raynaud obtains by taking invariants in the equivariant identity of Lemme 2
(Raynaud 1965, §4, p. 137). Let `X` be a proper smooth integral curve over a finite field `k`,
`U ⊆ X` a nonempty open, and `Λ` a finite field whose characteristic `ℓ` differs from that of `k`.
If `c` is a finite étale Galois cover of `U` with connected total space and group `Q` of order
prime to `ℓ`, the formula `TorsionEulerPoincareFormulaHolds k X U Λ F` holds for every finite
locally constant étale sheaf `F` of `Λ`-modules on `U` whose pullback to `c.P` is constant.
[`TorsionEulerPoincareFormulaSteps`](TorsionEulerPoincareFormulaSteps.md)

The theorem derives this compactly supported formula from four propositions.

```lean
def TorsionPrimeToCharGaloisCoverReductionStatement : Prop :=
  TorsionFinitePushforwardStatement.{u} → GaloisCoverInductionStatement.{u} →
    CyclicGaloisCoverCompactEulerTwistStatement.{u} → GaloisCoverBoundaryModuleStatement.{u} →
      TorsionPrimeToCharGaloisCoverStatement.{u}

theorem torsionPrimeToCharGaloisCoverReduction :
    TorsionPrimeToCharGaloisCoverReductionStatement.{u}
```

The four inputs are:

- `TorsionFinitePushforwardStatement` (Raynaud §4, Lemme 1, pp. 133–134): for a finite morphism
  `f : Y → X` of proper smooth integral curves over `k`, étale over `U`, the formula holds for a
  finite locally constant sheaf `G` on `f⁻¹(U)` if and only if it holds for `(f|_U)_* G`. Stated
  in `TorsionEulerPoincareFormulaSteps`.
- `GaloisCoverInductionStatement` (Raynaud §4, p. 137): for a connected Galois cover `c` of `U`
  with group `Q` and a subgroup `H`, the sheaf attached by `c` to `Ind_H^Q N` is `(f|_U)_*` of the
  sheaf attached to `N` by a connected Galois cover `c'` with group `H` of the open `f⁻¹(U)` of a
  curve `Y` finite over `X`. Stated in `TorsionEulerPoincareFormulaSteps`.
- `CyclicGaloisCoverCompactEulerTwistStatement`: for a connected Galois cover with cyclic group
  `Q` of order prime to `ℓ`, the sheaves attached to a finite-dimensional representation `M` and
  to its twist `Rep.res α M` by an automorphism `α` of `Q` have the same compactly supported Euler
  characteristic. Stated in [`TorsionCyclicGaloisCoverSteps`](TorsionCyclicGaloisCoverSteps.md).
- `GaloisCoverBoundaryModuleStatement`: for a Galois cover `c` with group `Q` and an ideal `𝔮`,
  there is a homomorphism `ψ` from the decomposition group `Gal(K(C)^sep / K_𝔮)` to `Q` such that
  the local Galois module `torsionBoundaryModule Λ F_N 𝔮` of the sheaf attached to any
  representation `N` is `N`, with `σ` acting as `N.ρ (ψ σ)`. Stated in
  [`TorsionCyclicGaloisCoverSteps`](TorsionCyclicGaloisCoverSteps.md).

The module also proves the unpackaged form `torsionPrimeToCharGaloisCover_of_inputs hb hc h1 h3 :
TorsionPrimeToCharGaloisCoverStatement`.

## Proof

Write `F_M = (c.associatedModuleFunctorOver Λ).obj M` for the sheaf attached to a representation
`M` of `Q` and `torsionEulerPoincareDefect k X U Λ F` for the defect
`χ_c(U_k̄, F) − rank(F) · χ_c(U_k̄, Λ) + Σ_{z ∉ U} deg(z) · sw_z(F)` of the formula, which vanishes
exactly when the formula holds (`torsionEulerPoincareFormulaHolds_iff_defect_eq_zero`).
The defect of `F_M` is additive on short exact sequences of finite-dimensional representations
(`torsionEulerPoincareDefect_associatedModule_add`) and depends only on the isomorphism class of
the sheaf (`torsionEulerPoincareFormulaHolds_congr`); these lemmas are in
`TorsionEulerPoincareFormulaReduction`.

1. **Swan conductors through `ψ`.** `representationSwanIntegral N ψ D` is the Swan integral
   `∫_0^∞ log_{|Λ|} (|N| / |N^{ψ(G^v)}|) dv` of a representation `N` of `Q` on which the
   decomposition group acts through `ψ`, with the upper ramification groups `G^v` of the
   completion datum `D`. If the local Galois module of `F` is `N` through `ψ`, then
   `torsionCompletionSwan Λ F D` equals this integral
   (`torsionCompletionSwan_eq_representationSwanIntegral`: the AddEquiv identifies the fixed
   vectors). For cyclic `Q` the integral does not change when `N` is twisted by an automorphism
   `α` (`representationSwanIntegral_res`): `α` is a power map `q ↦ q^m`, so a vector is fixed by
   `α(ψ(S))` exactly when it is fixed by `ψ(S)`, for every subgroup `S`
   (`forall_mem_fixed_mulEquiv_iff`). If `Q` acts trivially on `N`, every vector is fixed and the
   integrand is `log 1 = 0` (`representationSwanIntegral_eq_zero`). With
   `GaloisCoverBoundaryModuleStatement` this gives `torsionPointSwan_associatedModule_res` and
   `torsionPointSwan_associatedModule_trivial` for the sheaves `F_M`.
2. **Trivial representation** (`torsionEulerPoincareFormulaHolds_associatedModule_trivial`). The
   sheaf attached to the trivial representation `Λ` is isomorphic to the constant sheaf `Λ`
   (`Scheme.GaloisCover.associatedModuleFunctorOver_comparisons` of weil-conjectures); it has
   rank one and, by step 1, vanishing Swan conductors, so the formula holds for it.
3. **Permutation representations** (`torsionEulerPoincareDefect_associatedModule_funRep`). For a
   subgroup `K` of `Q`, the permutation representation `Λ[Q ⧸ K]` (the Library's `funRep` of the
   trivial representation) is isomorphic to `Ind_K^Q Λ` (`coindEquivFunRep` and Mathlib's
   `Rep.indCoindIso`). By `GaloisCoverInductionStatement` its sheaf is `(f|_U)_*` of the sheaf
   attached to the trivial representation by a connected cover with group `K`; by step 2 and
   `TorsionFinitePushforwardStatement` the defect vanishes.
4. **Cyclic groups** (`torsionEulerPoincareDefect_associatedModule_eq_zero_of_isCyclic`). Let `Q` be
   cyclic of order prime to `ℓ` and `c` connected. The function `M ↦ defect(F_M)` on
   representations of `Q` is additive, vanishes on the permutation representations by step 3,
   and is invariant under twisting by automorphisms of `Q`: the `χ_c` term by
   `CyclicGaloisCoverCompactEulerTwistStatement`, the rank term because `Rep.res α M` has the
   same underlying module (`torsionGenericRank_associatedModule`), and the Swan terms by step 1.
   `Langlands.FiniteRep.cyclicTwistInvariantVanishing`
   ([`CyclicTwistAdditive`](../../Representation/Finite/CyclicTwistAdditive.md)) then shows that
   it vanishes on every finite-dimensional representation.
5. **General groups** (`torsionPrimeToCharGaloisCover_of_inputs`). A sheaf `F` trivialized by `c`
   is isomorphic to `F_M` for a representation `M` of `Q`
   (`Scheme.GaloisCover.exists_finiteRing_module_descent` of weil-conjectures), and `M` is
   finite-dimensional because the pullback of `F_M` to `c.P` is the constant sheaf on `M`, which is
   finite. The defect is additive in `M`. For a cyclic subgroup `H` of order prime to `ℓ` and a
   finite-dimensional representation `N` of `H`, `GaloisCoverInductionStatement` writes the sheaf
   attached to `Ind_H^Q N` as `(f|_U)_*` of the sheaf attached to `N` by a connected cover with
   group `H`, whose defect vanishes by step 4, so by `TorsionFinitePushforwardStatement` the
   defect of the sheaf attached to `Ind_H^Q N` vanishes. Artin's induction theorem for modular
   representations, in the form `Langlands.FiniteRep.modularArtinInduction` (an additive real
   function on representations of `Q` over a field of characteristic `ℓ` that vanishes on the
   representations induced from cyclic subgroups of order prime to `ℓ` vanishes on all
   finite-dimensional representations), gives `defect(F_M) = 0`.

The hypothesis that the order of `Q` is prime to `ℓ` is not used in step 5: Artin's induction
theorem already reduces to cyclic subgroups of order prime to `ℓ`, and the hypothesis enters only
through `CyclicGaloisCoverCompactEulerTwistStatement` for these subgroups.

## Relation to Raynaud's proof

Raynaud proves Lemme 2 for an arbitrary finite Galois group `G`, in the Grothendieck group of the
group ring `R = F_ℓ[G]`: for the direct image `A = f_* A'` of a constant sheaf on the cover `C'`,
with its action of `G`, he compares both sides of the formula through Weil's formula (4) for the
characters of `G` on the `ℓ`-adic cohomology of `C'`, by reduction modulo `ℓ`
(pp. 134–136, remarks (a)–(c) and formula (3)). When the order of `G` is prime to `ℓ`, he then
takes `G`-invariants, which commute with every additive functor (p. 137); this gives the formula
for the sheaves trivialized by `G`, the statement `TorsionPrimeToCharGaloisCoverStatement`. The
reduction to such groups by Artin's induction theorem (in Swan's form for `F_ℓ[G]`) and the
induction step is on pp. 136–137.

The proof here is organized differently. It applies Artin's induction theorem and the induction
step first, to reduce to cyclic groups of order prime to `ℓ`. For a cyclic group it replaces the
character computation by two facts that Raynaud does not state. The first is the invariance of
`χ_c` under automorphisms of the group. It is derived from Weil's character identity, adapted to
compact supports and applied to each geometric component of the cover. The second is the
description of the local Galois modules. It then uses the algebraic statement that an additive,
automorphism-invariant function on representations of a cyclic group that vanishes on
permutation representations vanishes.

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286, 1965 (`raynaud-1965-bourbaki-286-euler-poincare`), §4,
  Lemme 1, pp. 133–134, Lemme 2 and its proof, pp. 134–136, and the end of the proof of
  Théorème 1, pp. 136–137.
