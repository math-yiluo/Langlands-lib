# A semisimple Hecke model of the Harris CM tower and Kottwitz's isolating function

This module states a finite semisimple Hecke model over the coefficient field `K` for the
`λ`-adic cohomology tower of the Harris CM Shimura varieties. It proves that the model gives
Kottwitz's isolating Hecke function,
`CMHarrisKottwitzIsolatingHeckeFunctionStatement` of
`Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction`. The module does not
prove the model statement.

Notation, as in the target module: `D`, `C`, … , `U` is the datum of the Harris CM tower at
the small level `U`, and `K_U = (inverseOpposite U.obj).subgroup` is its ordinary level.
`H^i(S, W)_λ = cmHarrisLambdaTowerCohomology … ℓ ρ … lam i` is the tower in degree `i` at
the place `λ = lam` of `K` above `ℓ`, a smooth representation of `GG(A_f)` over `K_λ` with a
commuting action of `Gal(F̄/F)`. `H_K` and `H_{K_λ}` are the level Hecke algebras of `K_U`
over `K` and `K_λ`.

## `CMHarrisTowerSemisimpleHeckeModelStatement`

Assume every nonzero element of `A` is a unit. Then there are:

- a bound `N₀ : ℕ`;
- `K`-vector spaces `B i` for `i : ℕ`, each a module over `H_K` compatible with `K`;

such that

- every `B i` is finite-dimensional over `K` and semisimple over `H_K`;
- `B i` has at most one element for `i > N₀`;
- for every rational place `ℓ` with both families of derived-category instances (universes
  `wS` and `wR`), every place `λ` of `K` above `ℓ` and every degree `i`, there is a
  `K_λ`-linear isomorphism `e : K_λ ⊗_K B i ≃ H^i(S, W)_λ^{K_U}` onto the vectors of the
  tower fixed by `K_U`. It satisfies
  `e((a • -) ⊗ K_λ (t)) = changeCoefficientRing (algebraMap K K_λ) a • e(t)` for every
  `a ∈ H_K`.

Origin. Kottwitz (1992, §1, printed p. 655) works with the Hecke algebra `ℋ_L` of a number
field `L` acting on the Betti cohomology `H^i(S_K(ℂ), 𝓕)`. He notes that these Hecke
modules are finite-dimensional, and uses Matsushima's formula (Borel–Wallach VII.5.2) for
the compact quotients. The statement is a derived consequence of these inputs, applied to
the Harris CM tower:

- `B i` is the Betti cohomology of `S_U(ℂ)` with coefficients in the local system of `W`,
  with its Hecke action over `K`. For a complex uniformization `u`, this is
  `(cmHarrisBettiComponentLevelCohomology D C ρ u.index i).obj (op U)`, the product over
  the copies of the quotient. `CMHarrisLambdaBettiNaturalityStatement` (module
  `Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityStatement`) states its comparison
  with the `λ`-adic level cohomology as presheaves on the small-level transporters;
- `e` is the comparison of Betti and `λ`-adic cohomology composed with the fixed-vector
  comparison of Harris–Taylor (2001), III.2
  (`CMHarrisLambdaTowerFixedVectorComparison`);
- semisimplicity comes from Matsushima's formula for the compact quotients, in the adelic
  form displayed by Kottwitz. Over `ℂ` the cohomology is the direct sum, over automorphic
  representations `π = π_f ⊗ π_∞` counted with multiplicity `m(π)`, of
  `π_f^{K_U} ⊗ H^i(𝔤, K_∞; π_∞ ⊗ W_ℂ)`. The Hecke algebra acts through the first factor,
  and each nonzero `π_f^{K_U}` is a simple Hecke module, so `ℂ ⊗_K B i` is semisimple.
  Semisimplicity descends to `K`. For a Hecke submodule `C` of `B i`, a Hecke-linear
  retraction `B i → C` is a solution of a finite system of linear equations with
  coefficients in `K`: it restricts to the identity on `C` and commutes with each element
  of a `K`-basis of the image of the Hecke algebra in `End_K(B i)`. A Hecke-linear
  retraction of `ℂ ⊗_K B i` onto `ℂ ⊗_K C` solves the system over `ℂ`, so the system has
  a solution over `K`;
- the bound `N₀` can be taken as the real dimension of `S_U(ℂ)`.

The model is uniform in `λ`, `ℓ` and the derived-category instances, as the isolating
function must be.

## `cmHarrisKottwitzIsolatingHeckeFunction_of_heckeModel`

The model statement implies `CMHarrisKottwitzIsolatingHeckeFunctionStatement` at the same
data and universes. Only the division hypothesis is used. The rank hypothesis and the
irreducibility of `ρ` are not needed for this step.

Proof.

1. `isolatingLevelHeckeElement` (module `Langlands.Shimura.LevelHeckeIsolatingElement`) is
   applied to `π_f`, its level `K_U` and the finite family `B i`, `i ≤ N₀`. This gives
   `h₀ ∈ H_K` with trace `1` on `π_f^{K_U}`. The hypotheses of the target supply
   admissibility, irreducibility over `K̄` and nonzero fixed vectors.
2. `finiteAdelicHeckeSupport` (module `HarrisTaylorCMKottwitzHeckeSupport`) writes `h₀` as
   `levelHeckeCombination (inverseOpposite U.obj) K s c` with representatives whose
   `p`-components lie in the image of `K_U` outside a finite set `S₁`. This gives the
   trace and unit clauses of `IsCMHarrisKottwitzIsolatingHeckeDatum`.
   `changeCoefficientRing_levelHeckeCombination` identifies the same combination over a
   field `M` with the image of `h₀`.
3. For every field `M` over `K_λ`, `heckeModelExtendScalars` turns the model at `λ` into
   a Hecke-compatible model `M ⊗_K B i ≃ (H^i(S, W)_λ ⊗_{K_λ} M)^{K_U}`.
4. Isolation. Let `τ'` be irreducible and admissible over `M` and not isomorphic to
   `π_f ⊗_K M`, with nonzero Hecke multiplicity space. If `τ'^{K_U} = 0` there is nothing
   to prove. Otherwise `τ'^{K_U}` is simple (`isSimpleModule_fixedVectors`). It is not
   isomorphic to `(π_f ⊗_K M)^{K_U}`, by `equiv_of_fixedVectors_equiv` and the
   irreducibility of `π_f ⊗_K M` (`isIrreducible_baseChange_of_absolute`). The two cited
   theorems of `Langlands.Shimura.LevelHeckeIrreducible` are the fixed-level forms of
   Renard, III.1.5, Theorem (i) and Theorem (ii) respectively. The second
   assertion of the isolating element applies for `i ≤ N₀`. For `i > N₀` the fixed vectors
   are zero, so the multiplicity space cannot be nontrivial.
5. Finiteness and trace projection, for `M = K_λ`. Finiteness of `N^i_λ` comes from the
   model. For `i ≤ N₀` the first assertion of the isolating element gives finiteness of
   `W^i(π_f)_λ` and the identity
   `tr(h_λ ∘ γ | N^i_λ) = tr(f ↦ γ ∘ f | W^i(π_f)_λ)`.
   `trace_heckeMultiplicityActionFunctor_ρ` identifies the right side with the trace of
   `γ` on the Hecke multiplicity space. For `i > N₀` both spaces are zero and both traces
   vanish.

The proof first applies `beta_reduce` to the goal and to the model. Instantiating the
statements leaves `β`-redexes in the argument `preservation`, and removing them keeps the
later unifications syntactic. The theorem raises `maxHeartbeats`, because its statement
contains the full Harris CM tower in several places.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655: the Hecke algebra over a number
  field acting on Betti cohomology, Matsushima's formula, and the isolating function.
- A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations
  of reductive groups*, VII.5.2 (Matsushima's formula), as quoted by Kottwitz.
- M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*
  (2001), III.2: the tower and its fixed vectors.
- D. Renard, *Représentations des groupes réductifs p-adiques*, French version dated
  9 July 2026, III.1.5, Theorem (i) and (ii), printed pp. 60–61: simplicity of nonzero
  fixed vectors and the equivalence criterion, used in the isolation step.
