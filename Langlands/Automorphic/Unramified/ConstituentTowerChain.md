# Chains of weak base changes through a prescribed class of constituents

Module `Langlands.Automorphic.Unramified.ConstituentTowerChain`, namespace
`Langlands.Automorphic`.

The Library's module `WeakInductionTowerChain` builds chains of successive weak base changes
up a prime cyclic tower from the hypothesis that every unitary datum at one level has a
unitary weak base change at the next level. This module builds chains whose constituents stay
in a prescribed class of cuspidal classes at every level, from a hypothesis about single
cuspidal classes of that class. The terminal Hecke-family result applies to any chain with the stated bottom datum
and successive weak base changes.

## Results

- `IsobaricData.exists_unitary_weakBaseChange_of_forall_mem`. Let `G` and `G'` be classes of
  positive-rank cuspidal classes over number fields `F` and `E` (with `E` an `F`-algebra and
  compact adele quotients). Suppose (`lift`) that every unitarizable class `c` in `G` has a
  unitary weak base change `A` to `E` (`IsWeakBaseChangeOf A (ofCuspidal c)`) all of whose
  constituents are in `G'`. Then every unitary isobaric datum `D` over `F` with all
  constituents in `G` has a unitary weak base change to `E` with all constituents in `G'`.
- `PrimeCyclicBaseChangeTower.exists_isobaricChain_of_step_of_forall_mem`. Let `T` be a
  `PrimeCyclicBaseChangeTower F K` with compact adele quotients at every level, and let
  `G i` be a class of positive-rank cuspidal classes at level `i`. Suppose (`hstep`) that at
  every step `i → i + 1`, every unitarizable class in `G i` has a unitary weak base change to
  level `i + 1` with all constituents in `G (i + 1)`. Then every unitary datum `D0` at level
  `0` with all constituents in `G 0` is the bottom of a chain `D : T.IsobaricChain` with
  `D 0 = D0` that is unitary, a successive weak base change
  (`IsSuccessiveWeakBaseChange`), and has all constituents of `D i` in `G i` for every `i`.
- `PrimeCyclicBaseChangeTower.IsobaricChain.endsAtHeckeFamily_of_isWeakAutomorphicInductionOf`.
  Assume `K/F` Galois, `F ⊆ M ⊆ K`, compact adele quotients for `F` and `K`, and the cuspidal
  transport statement `CuspidalArithmeticSpectralTransportStatement`. Let `S` be a cuspidal
  class of rank `r + 1` over `F` that is a weak automorphic induction of a Hecke character `χ`
  of `M`, and let `ρ : Fin (r + 1) → Gal(K/F)` meet every right coset of `Gal(K/M)` exactly
  once (`IsRightCosetFamily`). Then every chain `D` along `T` that starts at `S`
  (`StartsAtCuspidal`) and is a successive weak base change ends at the Hecke family of the
  conjugates `conjugateNormFamily χ ρ`, `i ↦ χ ∘ N_{K/M} ∘ ρ i` (`EndsAtHeckeFamily`).

## Proofs

*Sums.* Induction on the multiset `D`. The empty datum is its own weak base change
(`isWeakBaseChangeOf_zero`). For `c + D`, unitarity splits by `isUnitary_add` and `isUnitary_ofCuspidal`. The hypothesis `lift` gives a weak base
change of `c` and induction gives one of `D`. The lemma `IsWeakBaseChangeOf.add`
(module `IsobaricWeakBaseChangeSum`) adds them.

*Chains.* At each step a choice function sends a datum at level `i` to a weak base change
from the first result when the datum is unitary with all constituents in `G i`, and to `0`
otherwise. The chain is defined from `D0` by `Fin.induction`, as in the Library's
`exists_isobaricChain_of_step`. Induction on the level shows that every `D i` is unitary
with constituents in `G i`, so each step is a weak base change.

*The end.* The proof adapts the terminal comparison in
`exists_isobaricChain_endsAtHeckeFamily` to an arbitrary chain. From a system `sc` attached to `S` that is a weak induction of `χ`,
the bottom datum satisfies `TowerSpectralInvariant` with profile `underPowerProfile sc`
(`towerSpectralInvariant_ofCuspidal`, then `TowerSpectralInvariant.arithmeticComap` along
`T.bottomEquiv`, using the transport statement). The invariant passes up the chain
(`IsobaricChain.towerSpectralInvariant`) and to `K` along `T.topEquiv.symm`. At almost every
place `w` of `K` the eigenvalue multiset of an attached system is then
`underPowerProfile sc w`, which `eventually_power_eq_conjugateNormFamily` identifies with the
values of the conjugates at a uniformizer, the conjugates being unramified at `w`. The lemma
`IsobaricData.hasHeckeFamily_of_eventually` identifies the terminal Hecke family.

## Source

In the proof of Proposition 4.8, M. Harris uses the induction hypothesis to obtain the
cuspidal Mackey constituents \(P(a,i)\) and assembles their isobaric sum, weakly associated
to the restriction of the induced Galois family. See *The local Langlands conjecture for
`GL(n)` over a `p`-adic field, `n < p`*, Invent. Math. 134 (1998), printed p. 202.

Weak base change is in the sense of J. Arthur and L. Clozel, *Simple algebras, base change,
and the advanced theory of the trace formula*, Ann. of Math. Studies 120 (1989), Chapter III,
Definition 1.1, p. 199. The Library's `proposition48ExactStabilizerDistinctnessReduction`
obtains existence at each step from their Theorem III.4.2(c), p. 202. In the construction
here, `hstep` supplies a lift of each cuspidal constituent whose new constituents belong
to the prescribed class. The theorem sums these lifts to obtain the next isobaric datum.
