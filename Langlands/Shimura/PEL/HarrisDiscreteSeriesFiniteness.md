# Finiteness of the Harris discrete-series packet

Module `Langlands.Shimura.PEL.HarrisDiscreteSeriesFiniteness`.

The theorem `harrisDiscreteSeriesFiniteness` proves
`HarrisDiscreteSeriesFinitenessStatement.{u,v,w,a,h} D C ρ` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction`). It keeps the five
universes free and uses the instance `[FiniteDimensional L W]` of the statement. For an
irreducible coefficient `ρ` (`IsIrreducibleCoefficient D ρ`), a character `χ` of the
centre of `G = G(ℝ)` through which the coefficient representation acts, and a Haar
measure `μ` on the norm-one subgroup `G₁` (`normOne`, the slice `|ν| = 1`), it gives finitely many representations
`Q i : RealRepresentation D C`, `i : Fin m`. Every packet member
(`IsPacketMember D C ρ μ χ P`: discrete series for `μ`, central character `χ⁻¹`, and
the infinitesimal character of the contragredient coefficient) is
`RealRepresentation.IsEquivalent` to some `Q i`.

## Proof

The proof is a single application of
`harrisDiscreteSeriesFinitenessReduction D C ρ` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`). That theorem derives
the finiteness statement from three propositions about the Harris pair
`(𝔤, K_∞) = D.archimedeanPair C`. Each proposition has a proof in the Library:

1. `harrisGKFiniteness D C : HarrisGKFinitenessStatement D C` (module
   `Langlands.Shimura.PEL.HarrisGKFinitenessProof`). For a fixed scalar action of
   the centre of `U(𝔤)`, the irreducible admissible `(𝔤, K_∞)`-modules fall into
   finitely many isomorphism classes.
2. `harrisGKSubmodule D C : HarrisGKSubmoduleStatement D C` (module
   `Langlands.Shimura.PEL.HarrisGKSubmoduleProof`). A representation that is unitary
   on the slice `|ν| = 1` and has a central character contains an irreducible
   admissible `(𝔤, K_∞)`-module in its `K_∞`-finite vectors.
3. `harrisGKDetermination D C : HarrisGKDeterminationStatement D C` (module
   `Langlands.Shimura.PEL.HarrisGKDeterminationProof`). Two such representations with
   the same central character that contain a common irreducible `(𝔤, K_∞)`-module are
   equivalent, or equivalent after twisting by the sign of the multiplier `ν`.

The reduction proceeds as follows. Packet members share one infinitesimal character.
By (1) there are finitely many module classes `V i`, and by (2) every packet member
contains one of them. By (3), two packet members that contain the same `V i` agree up
to the sign twist. Two representatives for each `i` then cover every packet member up
to equivalence. The page of `HarrisDiscreteSeriesFinitenessReduction` gives the
details. Of the discrete-series condition, the argument uses only unitarity on
`|ν| = 1`. It does not use the square-integrability of matrix coefficients or the
measure `μ`.

## Sources

The statement is the analogue, for the Harris similitude group and its essentially
discrete series, of a classical count for semisimple groups. In Harish-Chandra,
*Discrete series for semisimple Lie groups. II. Explicit determination of the
characters*, Acta Math. 116 (1966), 1–111 (`harish-chandra-1966-discrete-series-ii`),
the connected semisimple group `G` is assumed acceptable from §39 on (printed p. 90).
From §40 on it has a compact Cartan subgroup `B`. Let `L` be the character lattice of
`B` and `L′` the set of its regular elements. Let `W` be the Weyl group of `(𝔤, 𝔟)`,
`W(λ)` the set of `s ∈ W` with `sλ ∈ L`, and `W_G` the normalizer of `B` in `G` modulo
`B`. For `λ ∈ L′` the introduction (printed p. 3) and Theorem 15 (printed pp. 94–95)
show that there are exactly `[W(λ)]/[W_G]` discrete-series classes with infinitesimal
character `χ_λ`. The proof of Theorem 15 shows that their characters form a basis of
the space of tempered invariant eigendistributions with eigencharacter `χ_λ`, and it
computes the dimension of that space. Theorem 16 (printed p. 96) then determines these
characters explicitly and parametrizes the discrete series by the `W_G`-orbits in
`L′`. Its proof uses the count of Theorem 15 (printed p. 99).

The Lean proof does not use characters. It combines Harish-Chandra's algebraic
finiteness theorem for irreducible `(𝔤, K)`-modules with a given infinitesimal
character (Wallach, *Real Reductive Groups I*, 1988, Theorem 5.5.6, pp. 155–156) with
the infinitesimal determination of irreducible unitary representations (Wallach,
Theorems 3.4.10–3.4.11, pp. 85–86). The three premise modules adapt these results to
the similitude group, whose centre is noncompact and whose multiplier can take both
signs.
