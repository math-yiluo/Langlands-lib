# The torus of `R_sc` in `L_sc` and its map to `A_R` (proof)

The module `Langlands.Endoscopy.Weighted.CoverLeviTorusProof` proves

`Langlands.Endoscopy.Weighted.coverLeviTorus : CoverLeviTorusStatement.{u, v, w, w'}`,

the proposition of [CoverArrangementInputs](CoverArrangementInputs.md), for all
universes and without further hypotheses. The statement module is used
unchanged.

For the data of the statement (`CL : CoverLevi FLv` with `L_sc = CL.levi`,
`R_sc = CL.small`, `πR : R_sc ⟶ R`, and the torus `V.torus` of `R` with
`V.fM : V.torus ⟶ R`), the torus `S` is the split component `A` of `R_sc`,
that is, its maximal central split torus `k : A ⟶ R_sc`. The map is
`fM = [e] ≫ k`, where `[e]` is multiplication by a positive integer `e` on `A`.

## Auxiliary declarations

- `CoverLevi.exists_cocharacter_torusCentralizer_levi`: `L_sc` is the
  centralizer in `D_sc` of a cocharacter. The proof is that of
  `CoverLevi.exists_cocharacter_torusCentralizer` (module
  [CoverLeviTorusCentral](CoverLeviTorusCentral.md)), applied to the cocharacter
  `FLv.ν ≫ V.f ≫ i₀` of `D`, whose dynamic centralizer is `L_Q`
  (`FLv.represents`), and to `CL.preimage`.
- `CoverLevi.isConnectedReductive_levi`: `L_sc` is connected reductive
  (`dynamicCentralizerReductive`, as for `R_sc`).
- `CoverLevi.isConnectedReductive_R`: `R` is connected reductive. It is the
  dynamic centralizer in `D` of `centralizingCocharacter V.split (V.f ≫ i₀)`
  (`centralizingCocharacter_spec` and `V.centralizer`).
- `LeviTorus.isCentral_fM`: `V.fM` is central in `R`, since `R` centralizes
  `V.fM ≫ (R → D) = V.f ≫ i₀` (`isCentral_of_range_le_torusCentralizer`).
- `restrictCharacter_groupHom_comp`: restricting `χ` along `g ≫ f` is
  restricting along `f`, then composing with `g`.

## Proof of `coverLeviTorus`

1. `CoverLevi.exists_splitComponent_torusCentralizer` gives: `R_sc` is connected
   reductive; it has a split component `k : A ⟶ R_sc`; and the centralizer of
   `k` in `L_sc` is represented by `CL.rIncl`. `splitComponentStatement` gives
   a split component `kR : A_R' ⟶ R` of `R`.
2. `V.fM` and `k ≫ πR` (by `CoverLevi.isCentral_comp_πR`) are central
   homomorphisms from split tori to `R`. By `IsSplitComponent.exists_factor` they
   factor through `kR`: `g₁ ≫ kR = V.fM` and `g₂ ≫ kR = k ≫ πR`.
3. `g₁ : V.torus ⟶ A_R'` satisfies the hypotheses of
   `IsSplitTorus.exists_comp_eq_nsmul_of_characters` (module
   [CoverLeviTorusLattice](CoverLeviTorusLattice.md)).
   - **Injectivity.** Let `δ` be a character of `A_R'` with `g₁ ≫ δ = 0`. The
     restrictions of rational characters of `R` have finite index in `X^*(A_R')`
     (`IsSplitComponent.finiteIndex_range_characterRestrict`). So some
     `n • δ` with `n > 0` is the restriction of a character `c` of `R`. Then
     `c` restricts to zero along `V.fM = g₁ ≫ kR`. By `V.injective`, `c = 0`.
     So `n • δ = 0`, and `δ = 0` because `X^*(A_R')` is torsion free.
   - **Finite index.** For `ψ` a character of `V.torus`, `V.finiteIndex` gives
     `n > 0` and `χ` with `χ ∘ V.fM = n • ψ`. Then `kR ≫ χ` works.

   This gives `e > 0` and `g' : A_R' ⟶ V.torus` with `g' ≫ g₁ = e • 𝟙`.
4. Put `τ = g₂ ≫ g' : A ⟶ V.torus` and `fM = [e] ≫ k`. Then
   `[e] ≫ g₂ = τ ≫ g₁`, both being `e • g₂`. Also restriction along `fM` is `e`
   times restriction along `k`.

The seven conditions:

1. `A` is a split torus (part of `IsSplitComponent k`).
2. **Finitely many relative roots.** `L_sc` is connected reductive, hence
   smooth and of finite type over `F`. `IsSplitTorus.finite_relativeRoots`
   applies to `fM ≫ CL.rIncl`.
3. **Centralizer.** `[e]` is flat and surjective on the torus `A`
   (`IsTorus.flat_and_surjective_multiplication`), and quasi-compact since `A`
   is affine. So it does not change centralizers
   (`torusCentralizer_comp_of_fpqc`). The centralizer of `fM ≫ CL.rIncl` is that
   of `k ≫ CL.rIncl`, which is `R_sc` by step 1.
4. **Injectivity on characters.** If `e • (χ ∘ k) = e • (χ' ∘ k)`, then
   `χ ∘ k = χ' ∘ k`, since `X^*(A)` is torsion free. Restriction to the split
   component of the connected reductive `R_sc` is injective
   (`characterRestrict_injective_of_centralSplitTorusCharacter` with the
   Library's `centralSplitTorusCharacter`).
5. **Finite index.** For `ψ ∈ X^*(A)`, some `n • ψ` with `n > 0` is a
   restriction `χ ∘ k` (`IsSplitComponent.finiteIndex_range_characterRestrict`).
   Then `χ ∘ fM = (n e) • ψ`.
6. **Compatibility.** `fM ≫ πR = [e] ≫ g₂ ≫ kR = τ ≫ g₁ ≫ kR = τ ≫ V.fM`,
   by step 2 and `[e] ≫ g₂ = τ ≫ g₁`.
7. **Injectivity on real cocharacters.** First, `τ` is injective on integral
   cocharacters. Let `ν : 𝔾_m ⟶ A` with `ν ≫ τ = 0`. By condition 6 and
   `CoverLevi.comp_eq`, the cocharacter
   `y = (e • ν) ≫ k ≫ CL.rIncl ≫ CL.incl` of `D_sc` satisfies
   `y ≫ π ≫ d = 0 ≫ V.fM ≫ (R → D)`, which is trivial. Since `d` is a
   monomorphism (`CoverLevi.mono_d`), `y ≫ π` is trivial. The kernel of the
   central isogeny `π` has an exponent `N > 0`
   (`isCentralFppfCover_of_isCentralIsogeny` and
   `IsCentralFppfCover.exponent`), so `y^N` is trivial. Now
   `y^N = (N e • ν) ≫ k ≫ CL.rIncl ≫ CL.incl`
   (`MonObj.pow_comp`, `Grp.Hom.hom_pow`, `Mon.Hom.hom_pow`). Here
   `k ≫ CL.rIncl ≫ CL.incl` is a monomorphism: `k` is a closed immersion and
   `CL.preimageR` gives a monomorphism `R_sc → D_sc`. Therefore
   `(N e) • ν = 0`, and `ν = 0` because the cocharacter lattice of `A` is
   torsion free (`IsSplitTorus.cocharacter_eq_zero_of_nsmul_eq_zero`).

   Finally, `cocharacterMapReal τ` is the base change `ℝ ⊗[ℤ] -` of
   `cocharacterMapInt τ` (`LinearMap.baseChange_eq_lTensor`). It is injective
   because `ℝ` is flat over `ℤ` (`Module.Flat.lTensor_preserves_injective_linearMap`).

## Provenance

The statement records the facts on `A_{R_sc}` used by Waldspurger, *À propos du
lemme fondamental pondéré tordu* (2009), §4.4, pp. 144–147. The proof is
internal: it takes `S` to be the split component of `R_sc` itself, composed with
a multiplication `[e]` so that its map to `A_R` lifts to `V.torus`. This is the
choice described in the Markdown of the statement.
