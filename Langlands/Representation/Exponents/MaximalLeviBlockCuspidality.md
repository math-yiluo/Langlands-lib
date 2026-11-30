# Objects of the twist block of a supercuspidal representation are supercuspidal

Module
`Langlands.Representation.Exponents.MaximalLeviBlockCuspidality`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

## Provenance

This module supports the proof of Renard, *Représentations des groupes réductifs p-adiques*
(2026), VII.1.3, Corollary (iii), printed pp.226–227 / PDF pp.232–233. Renard's proof
applies VI.5.3 (printed p.173 / PDF p.179), which is stated for a supercuspidal
representation of `M`, to an arbitrary object `τ` of the block `M(M)_D`. So it uses, without
comment, that every object of the block of `ρ` is supercuspidal (all its proper Jacquet
modules vanish). In the proof of VI.5.3 this is what makes the pieces of the geometric lemma
vanish when `M ∩ w·L` is a proper Levi subgroup of `M`. The Lean proof records
this as hypothesis `hsc` of `MaximalLeviBlockFullness`. This module derives `hsc` from
Renard VI.5.2. The derivation is internal: it combines two lemmas of the module
`MaximalLeviBlockInduction`, `isSupercuspidal_of_forall_irreducible_isSubquotient` (from
VI.5.2) and `properJacquet_subsingleton_of_unramifiedTwist_linearEquiv`. It works for
representations of infinite length.

## Result

`inTwistBlock_properJacquet_subsingleton h52 p l hp hl ρ hcusp`.

Inputs:

- `h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v}`. This is Renard VI.5.2
  in the Library's encoding, taken as a hypothesis. The Library proves it as
  `leviInductionNoSupercuspidalSubquotient`.
- A represented parabolic `p : P ⟶ G` with rational Levi `l : M ⟶ P`. The group `M(F)` carries
  `leviPointTopology l hl`.
- `ρ`, a smooth representation of `M(F)` in universe `max u v`.
- `hcusp`: every proper normalized Jacquet module `jacquetFunctor p' l' r' … ρ` of `ρ` (over a
  parabolic `p' : P' ⟶ M` with `¬ IsIso p'`) is `Subsingleton`.

Conclusion: let `X` be a smooth representation of `M(F)` with
`InTwistBlock (Plancherel.unramifiedCharacters (fun χ => (rationalNormCharacters M χ).toMul)) ρ X`,
that is, every irreducible subquotient of `X` is an unramified twist of `ρ` (the target's
`InBlockM`). Then for every parabolic `p' : P' ⟶ M` with `¬ IsIso p'`, the normalized Jacquet
module `(jacquetFunctor p' l' r' hp' hr' hl' hmul').obj X` is `Subsingleton`.

This conclusion is literally the hypothesis `hsc` of section `Main` of
`MaximalLeviBlockFullness`, which `leviInduction_full_of_inTwistBlock` and
`leviCounit_blockInput` use. For the target's `ρ` (supercuspidal, so `hcusp` holds), it therefore
supplies `hsc` from VI.5.2 alone.

## Proof

1. Each twist of `ρ` is supercuspidal. Let `σ` satisfy `IsTwistBy`, with an unramified
   character `ψ` and a linear equivalence `T : ρ ≃ σ` intertwining the `ψ`-twist of `ρ` with
   `σ`. Then `properJacquet_subsingleton_of_unramifiedTwist_linearEquiv ρ σ hcusp ψ T hT` gives
   vanishing proper Jacquet modules for `σ`. The topology on `M(F)` used there is
   `RationalPointFamily.pointTopology`, which is definitionally `leviPointTopology l hl`.
2. By `InTwistBlock`, every irreducible subquotient of `X` is such a twist, hence
   supercuspidal.
3. `isSupercuspidal_of_forall_irreducible_isSubquotient h52 M hl.isConnectedReductive X` turns
   step 2 into `IsSupercuspidal X`. This unfolds to the stated vanishing of all proper
   Jacquet modules of `X`.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
