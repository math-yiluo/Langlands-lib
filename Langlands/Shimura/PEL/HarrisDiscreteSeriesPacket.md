# The Harris discrete-series packet

Module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPacket`.

The theorem `harrisDiscreteSeriesPacket` proves
`HarrisDiscreteSeriesPacketStatement.{u,v,w,a,h} D C ρ` (module
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`) for every central simple unitary
datum `D` of rank `n`, signature charts `C`, and algebraic representation `ρ` of
`D.rationalInvolution` over `L` on a finite-dimensional space `W`
(`[FiniteDimensional L W]`). The five universes stay free.

For an irreducible coefficient `ρ` (`IsIrreducibleCoefficient D ρ`), a character `χ`
of the centre of `G = G(ℝ)` through which the coefficient representation acts, and a
Haar measure `μ` on the norm-one subgroup `G₁`, it gives a number `m > 0` and
representations `packet i : RealRepresentation D C`, `i : Fin m`, such that

- the `packet i` are pairwise not `RealRepresentation.IsEquivalent`;
- each `packet i` is a packet member (`IsPacketMember D C ρ μ χ`: essentially
  discrete series for `μ`, central character `χ⁻¹`, and the infinitesimal character of
  the contragredient coefficient);
- every packet member is equivalent to some `packet i`.

## Proof

The proof is one application of `harrisDiscreteSeriesPacketReduction D C ρ` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction`), which derives the packet
statement from two propositions with the same hypotheses and universes:

1. `HarrisDiscreteSeriesExistenceStatement`: some packet member exists. It is proved
   by `harrisDiscreteSeriesExistence D C ρ` (module
   `Langlands.Shimura.PEL.HarrisDiscreteSeriesExistence`), which constructs a member
   from the ball discrete series at the distinguished real place and unitarized
   finite-dimensional representations at the compact places.
2. `HarrisDiscreteSeriesFinitenessStatement`: finitely many representations represent
   every packet member up to equivalence. It is proved by
   `harrisDiscreteSeriesFiniteness D C ρ` (module
   `Langlands.Shimura.PEL.HarrisDiscreteSeriesFiniteness`), through the finiteness of
   irreducible admissible `(𝔤, K_∞)`-modules with a given infinitesimal character.

The reduction chooses, among the finitely many given representations, those
equivalent to some packet member, picks one packet member in each of their
equivalence classes, and lists these without repetition; existence makes the list
nonempty. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

## Sources

Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination
of the characters*, Acta Math. 116 (1966), 1–111
(`harish-chandra-1966-discrete-series-ii`), Theorem 16 (§41, printed p. 96): for a
connected acceptable semisimple group with a compact Cartan subgroup, every regular
weight `λ` gives a discrete-series class `ω(λ)`, and `ω(λ₁) = ω(λ₂)` exactly when
`λ₁, λ₂` are conjugate under `W_G`. So the classes with the infinitesimal character of
`λ` form a nonempty finite set, of `[W(λ)]/[W_G]` elements by the introduction
(printed p. 3). Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math. 108
(1992), 653–665 (`kottwitz-1992-lambda-adic-simple-shimura`), printed p. 657, uses
this packet for the similitude group `G(ℝ)`: the essentially discrete-series
representations with central character `χ⁻¹` and the infinitesimal character of the
contragredient of the coefficient. The Lean proof does not follow Harish-Chandra's
character-theoretic argument; it combines the existence and finiteness theorems named
above.
