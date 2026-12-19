# Cocharacters of `A_R` in the derived group come from the split centre of the cover

The module `Langlands.Endoscopy.Weighted.CoverDerivedCocharacterProof` gives two proofs of
[`CoverDerivedCocharacterStatement.{u, v, w, w'}`](CoverDerivedCocharacter.md), without
further hypotheses:

- `Langlands.Endoscopy.Weighted.coverDerivedCocharacter` applies a general lemma on additive
  maps out of the group of rational characters.
- `Langlands.Endoscopy.Weighted.CoverDerivedCocharacter.coverDerivedCocharacter` constructs
  an additive section up to a multiple on the character lattice of `A_{R_sc}`.

Both proofs use only `propext`, `Classical.choice` and `Quot.sound` as axioms.

Notation as in the statement: `CL.d : D_der ⟶ D` is the derived group,
`CL.π : D_sc ⟶ D_der` the simply connected cover, `R_sc = CL.small` the preimage of
`R` in `D_sc`, with `CL.rIncl ≫ CL.incl : R_sc ⟶ D_sc` and `CL.πR : R_sc ⟶ R`;
`A_{R_sc} = CA.Vs.torus` with `CA.Vs.fM : A_{R_sc} ⟶ R_sc`, and `CA.τ : A_{R_sc} ⟶ A_R`.
The given data are a cocharacter `ν` of `A_R = V.torus` and `κ : 𝔾ₘ ⟶ D_der` with
`κ ≫ CL.d = ν ≫ V.f ≫ i₀`.

## Source and common argument

The statement is the group-theoretic half of the identification of `𝔞_{R_sc}` with the part
of `𝔞_R` orthogonal to `𝔞_D` used in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.4, p. 147. The sketch in the statement module first
shows that a lift of a multiple of `κ` is central in `R_sc`. Neither proof here needs this
step. Both construct a cocharacter of `A_{R_sc}` from the pairings of the lift with rational
characters of `R_sc`, and compare its image under `τ` with a multiple of `ν` by testing on
characters of `A_R`.

## Auxiliary declarations (namespace `CoverDerivedCocharacter`)

- `restrictCharacter_comp`: restricting a rational character `χ` of `N` along
  `f ≫ g` (with `f` out of a commutative group scheme) is restricting
  `characterRestrict g χ` along `f`. This holds by associativity of composition.
- `exists_hom_comp_restrictCharacter_eq_nsmul`: let `A` be a split torus,
  `f : A ⟶ M` a homomorphism, and suppose restriction of rational characters
  along `f` is injective and each character of `A` has a positive multiple
  restricted from `M`. Then for every additive map
  `φ : X^*(M) → X^*(T)` there are `e > 0` and `ξ : T ⟶ A` with
  `ξ ≫ (χ restricted along f) = e • φ χ` for every rational character `χ` of `M`.

  Proof: `X^*(A)` is finitely generated (`IsSplitTorus.finite_characterLattice`).
  Choose generators `s`, and for each `ψ` a multiple `n ψ > 0` with
  `n ψ • ψ` restricted from a character of `M`. Let `e` be the product of the
  `n ψ` over `s`. By induction over the span of `s`, every `e • ψ` is the
  restriction `r (G ψ)` of some character `G ψ` of `M`. By injectivity of `r`,
  `ψ ↦ φ (G ψ)` is additive. Its associated homomorphism
  `ξ = IsSplitTorus.homOfCharacterMap` ([CharacterMapHom](../../GroupScheme/Torus/CharacterMapHom.md))
  satisfies `ξ ≫ r χ = φ (G (r χ)) = φ (e • χ) = e • φ χ`. The middle step
  holds because `G (r χ) = e • χ`, again by injectivity.

## Proof of `coverDerivedCocharacter`

1. **Lift a multiple of `κ`.** `π` is a central isogeny
   (`CL.isCover.isSimplyConnectedCover.isCentralIsogeny`), hence a central fppf
   cover (`isCentralFppfCover_of_isCentralIsogeny`,
   [CoverPreimageCharacters](../../GroupScheme/SimplyConnected/CoverPreimageCharacters.md)).
   Its kernel has some exponent `N > 0`. `CentralPowerLift.exists_comp_eq_multiplication_comp`
   ([PowerLift](../../GroupScheme/CentralIsogeny/PowerLift.md)) gives
   `Φ : G_m ⟶ D_sc` with `Φ ≫ π = [2N] ≫ κ`. Multiplication by `2N` on `G_m` is
   `(2N) • 𝟙`. With the hypothesis on `κ` and `V.inLevi`, this gives
   `Φ ≫ π ≫ d = ((2N) • ν) ≫ V.fM ≫ (R ⟶ D)`.
2. **The lift lies in `R_sc`.** So the image of `Φ` lies in the preimage
   under `π ≫ d` of the image of `R ⟶ D`. That preimage is represented by
   `CL.rIncl ≫ CL.incl` (`CL.preimageR`). `SubgroupFunctor.IsRepresentedBy.factorHom_comp`
   factors `Φ = ψ ≫ CL.rIncl ≫ CL.incl` with `ψ : G_m ⟶ R_sc`. Since `R ⟶ D`
   is a monomorphism of group schemes (`V.centralizer.hom_ext`) and
   `CL.comp_eq` relates `πR` to `π ≫ d`, this gives
   `ψ ≫ πR = ((2N) • ν) ≫ V.fM`.
3. **A cocharacter of `A_{R_sc}`.** Apply
   `exists_hom_comp_restrictCharacter_eq_nsmul` with `A = A_{R_sc}`,
   `f = CA.Vs.fM` (hypotheses from `CA.Vs.injective`, `CA.Vs.finiteIndex`),
   `T = G_m` and `φ = characterRestrict ψ`. This gives `e > 0` and
   `ξ : G_m ⟶ A_{R_sc}` with `ξ ≫ (χ restricted along CA.Vs.fM) = e • (χ restricted along ψ)`
   for every rational character `χ` of `R_sc`.
4. **Compare in `A_R`.** The claim is `ξ ≫ τ = (e · 2N) • ν`, so the statement
   holds with `n = e · 2N` and `νs = ξ`. Cocharacters of the split torus `A_R`
   are determined by their pairings with characters (`V.split.hom_ext_of_characters`).
   For a character `c` of `A_R`, `V.finiteIndex` gives `n' > 0` and a rational
   character `χ` of `R` with `χ ∘ V.fM = n' • c`. By `CA.compat`
   (`CA.Vs.fM ≫ πR = τ ≫ V.fM`, in the form used through
   `restrictCharacter_groupHom_comp` of [CoverLeviTorusProof](CoverLeviTorusProof.md)),
   step 3 applied to `χ ∘ πR`, and step 2:

   `(ξ ≫ τ) ≫ (χ ∘ V.fM) = ξ ≫ (χ ∘ πR ∘ CA.Vs.fM) = e • (χ ∘ πR ∘ ψ)
   = e • ((2N) • ν ≫ χ ∘ V.fM) = (e · 2N) • (ν ≫ χ ∘ V.fM)`.

   Substituting `χ ∘ V.fM = n' • c` gives
   `n' • ((ξ ≫ τ) ≫ c) = n' • (((e · 2N) • ν) ≫ c)` in `X^*(G_m)`. Since
   `X^*(G_m)` is torsion free (`isSplitTorus_gm.eq_zero_of_nsmul_eq_zero`,
   [CoverLeviTorusLattice](CoverLeviTorusLattice.md)) and `n' > 0`,
   `(ξ ≫ τ) ≫ c = ((e · 2N) • ν) ≫ c`.

## Proof of `CoverDerivedCocharacter.coverDerivedCocharacter`

Here `restrictCharacterHom f` from [LeviTorusPairing](LeviTorusPairing.md) is the additive
map `χ ↦ f ≫ χ` on rational characters for `f : A ⟶ M` with `A` commutative.
`restrictCharacterHom_apply` identifies its value with `restrictCharacter f χ`.
The composition rule is `CoverDerivedCocharacter.restrictCharacter_comp`.

1. **Lift through the cover.** `CL.π` is a central isogeny (from
   `CL.isCover.isSimplyConnectedCover`). By `IsCentralIsogeny.exists_pow_eq_one_kernel` its
   kernel is killed by some `N > 0`, and `IsCentralIsogeny.exists_comp_eq_multiplication_comp`
   gives `Φ : 𝔾ₘ ⟶ D_sc` with `Φ ≫ CL.π = [2N] ≫ κ`. With `V.inLevi`
   (`V.f ≫ i₀ = V.fM ≫ (R → D)`) this gives
   `Φ ≫ CL.π ≫ CL.d = ((2N) • ν) ≫ V.fM ≫ (R → D)`.
2. **The lift lies in `R_sc`.** By step 1 the image of `Φ` lies in the preimage of `R` under
   `CL.π ≫ CL.d`, which `CL.preimageR` represents. So `Φ = φ ≫ CL.rIncl ≫ CL.incl` for
   `φ = CL.preimageR.liftOfLE Φ _ : 𝔾ₘ ⟶ R_sc` (`SubgroupFunctor.IsRepresentedBy.liftOfLE_comp`).
   By `CoverLevi.comp_eq` and step 1, `φ ≫ CL.πR` and `((2N) • ν) ≫ V.fM` agree after
   composition with `R → D`, which is a monomorphism (`V.centralizer`). Hence
   `φ ≫ CL.πR = ((2N) • ν) ≫ V.fM`.
3. **A cocharacter of `A_{R_sc}`.** The character lattice of `A_{R_sc}` is finitely
   generated (`CA.Vs.split.finite_characterLattice`). For each generator `ψ`,
   `CA.Vs.finiteIndex` gives `n_ψ > 0` with `n_ψ • ψ` restricted from a rational character
   of `R_sc`. With `e` the product of the `n_ψ`, induction over the span shows that `e • ψ` is
   restricted from `R_sc` for every character `ψ` of `A_{R_sc}`. Restriction along
   `CA.Vs.fM` is injective (`CA.Vs.injective`), so choosing these preimages defines an
   additive map `Gχ` from the characters of `A_{R_sc}` to the rational characters of `R_sc`,
   with `Gχ (χ ∘ CA.Vs.fM) = e • χ`. Composing `Gχ` with restriction along `φ` gives an
   additive map from the characters of `A_{R_sc}` to the characters of `𝔾ₘ`. Then
   `IsSplitTorus.homOfCharacterMap` gives a cocharacter `μs` of `A_{R_sc}`, and
   `IsSplitTorus.homOfCharacterMap_comp` gives
   `μs ≫ (χ ∘ CA.Vs.fM) = e • (φ ≫ χ)` for every rational character `χ` of `R_sc`.
4. **Comparison on `A_R`.** Take `n = e · 2N > 0` and `νs = μs`. By
   `IsSplitTorus.hom_ext_of_characters` it suffices to show
   `(μs ≫ CA.τ) ≫ ψ = (n • ν) ≫ ψ` for every character `ψ` of `A_R`. `V.finiteIndex` gives
   `m > 0` and a rational character `χ` of `R` with `χ ∘ V.fM = m • ψ`. Then
   `m • ((μs ≫ CA.τ) ≫ ψ) = μs ≫ CA.τ ≫ V.fM ≫ χ = μs ≫ CA.Vs.fM ≫ CL.πR ≫ χ`
   (`CA.compat`), which by step 3 is `e • (φ ≫ CL.πR ≫ χ)`, and by step 2 this is
   `e • ((2N) • ν) ≫ V.fM ≫ χ = m • ((n • ν) ≫ ψ)`. The characters of `𝔾ₘ` form a torsion
   free group (`IsSplitTorus.eq_zero_of_nsmul_eq_zero` for `isSplitTorus_gm`), so the
   difference of the two sides, killed by `m`, is zero.
