# Proof of the reduction to the Jacquet module

The theorem `finitelyGeneratedAdmissibleGKFiniteLengthReduction` proves
`FinitelyGeneratedAdmissibleGKFiniteLengthReductionStatement`: the existence of minimal
parabolic pairs, Casselman's theorem on `X/𝔫X`, Osborne's finite generation over `U(𝔫_ℂ)`,
the exactness of the Jacquet module and the
finite length of the Jacquet module imply that every finitely generated admissible
`(𝔤_ℂ, K)`-module `X` of a linear real reductive group of inner type has finite length
(`GKModule.HasFiniteLength`: both chain conditions on the subspaces stable under `K` and
`𝔤_ℂ`).

## The argument

The proof follows Wallach, *Real Reductive Groups I* (1988), proof of Theorem 4.2.1,
printed p. 112. Choose a minimal parabolic pair `P` and put `J = j(X) = X^*[𝔫]`. For a
stable subspace `W` of `X` let

```
Φ(W) = J ∩ W^⊥,
```

the forms in the Jacquet module vanishing on `W`. Since `J` is `𝔤_ℂ`-stable (first part of
the finite length statement) and `W` is `𝔤_ℂ`-stable, `Φ(W)` is a `𝔤_ℂ`-stable subspace
of `J` (`GKModule.isLieStableDual_inf_dualAnnihilator`), so `Φ` maps the stable subspaces of
`X` to `X.JacquetSubmodules P`. Wallach uses the same subspaces `M_j` for a decreasing chain
`V_1 ⊇ V_2 ⊇ ⋯`.

`Φ` is strictly antitone. It is antitone because `W ≤ W'` gives `W'^⊥ ≤ W^⊥`. For strictness
let `W < W'`; it suffices to find `μ ∈ J` that vanishes on `W` and not on `W'`.

1. `W'` with the restricted actions is a `(𝔤_ℂ, K)`-module `V` (`GKModule.ofStable`), and
   `W` is a stable subspace of it; `Q = V/W` with the quotient actions is again a
   `(𝔤_ℂ, K)`-module (`GKModule.quotientOf`, using `isGKModule_quotient`).
2. `V` is admissible because it injects into `X` (`IsAdmissibleGKModule.of_injective`), and
   `Q` is admissible as a quotient of `V` (`IsAdmissibleGKModule.of_surjective`, which uses
   the finiteness and continuity axioms of `V`).
3. `V` is finitely generated over `U(𝔤_ℂ)` because `U(𝔤_ℂ)` is Noetherian
   (`envelopingNoetherian`) and `V` is a `U(𝔤_ℂ)`-submodule of the finitely generated
   module `X` (`GKModule.isFinitelyGenerated_of_injective`); `Q` is finitely generated as a
   quotient of `V` (`GKModule.isFinitelyGenerated_of_surjective`). In both lemmas the map is
   `U(𝔤_ℂ)`-linear by `envelopingAction_intertwine`.
4. `Q` is nonzero, since an element of `W' \ W` has nonzero image. Casselman's theorem gives
   `𝔫Q ≠ Q`, so there is a nonzero linear form `λ̄` on `Q` vanishing on `𝔫Q`
   (`Submodule.exists_le_ker_of_lt_top`).
5. The form `λ = λ̄ ∘ (V → Q)` lies in `j(V)`: the quotient map commutes with the Lie
   actions, so it maps `𝔫V` into `𝔫Q` (`GKModule.map_nilradicalPower_le`), and `λ` vanishes
   on `𝔫V`.
6. Osborne's statement makes `X` finitely generated over `U(𝔫_ℂ)`, and exactness applied
   to the inclusion `V → X` gives `μ ∈ J` with `μ|_{W'} = λ`. Then `μ`
   vanishes on `W`, because `λ̄` does on the image of `W`, which is zero; and `μ` does not
   vanish on `W'`, because `λ ≠ 0` (the quotient map is surjective and `λ̄ ≠ 0`).

Wallach phrases steps 4–6 through the exact sequences `0 → j(V_k/V_j) → j(V_k) → j(V_j) → 0`
and Theorem 4.1.5 (1); the argument above uses the same two inputs, Casselman's theorem for
the subquotient and exactness for the inclusion, directly.

Finally, a strictly antitone map into a lattice with both chain conditions transfers them:
`StrictAnti.wellFoundedLT` turns the ascending chain condition of `X.JacquetSubmodules P`
into the descending chain condition of the stable subspaces of `X`, and
`StrictAnti.wellFoundedGT` turns the descending one into the ascending one. Wallach derives
only the descending chain condition this way; the ascending one also follows from the
Noetherian property used in step 3.

## Helper results

- `GKModule.map_nilradicalPower_le`: a linear map commuting with the Lie actions maps
  `𝔫^k X` into `𝔫^k Y` (induction on `k`).
- `GKModule.ofStable` and `GKModule.quotientOf`: the `(𝔤_ℂ, K)`-modules on a stable
  subspace and on the quotient by a stable subspace.
- `GKModule.isFinitelyGenerated_of_surjective` and `GKModule.isFinitelyGenerated_of_injective`:
  transfer of finite generation over `U(𝔤_ℂ)`.
- `GKModule.isLieStableDual_inf_dualAnnihilator`: stability of `J ∩ W^⊥`.
