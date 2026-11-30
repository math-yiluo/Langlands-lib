# The local monodromy at ∞ is a continuous ℓ-adic representation

Module `Langlands.Correspondence.Laumon.InfinityMonodromyLadic`.

Let `k` be a field, `ℓ` a prime, `E = PadicAlgCl ℓ`, `A = fourierLine k` the affine line over `k`
and `K` a bounded constructible complex on `A`. The module
`Langlands.Correspondence.Laumon.FourierRanks` defines the local monodromy at `∞`,

`infinityMonodromy k ℓ K n = (𝓗ⁿK)_{η_∞}`,

a finite-dimensional `E`-representation of `Gal(k((1/x))^sep/k((1/x)))`: the monodromy
representation of the pullback of `𝓗ⁿK` to the henselian punctured trait at `∞`, restricted along
`completionRestriction k` to the absolute Galois group of the completion `k((1/x))` (and the zero
representation when that pullback is not lisse).

In Laumon 1987 the source of these properties is (2.1.2) with Remarque (2.1.2.1), p. 152.
Section (2.1.1), p. 151, sets up a henselian trait with its Galois group `G`, inertia group and
ramification filtration. Section (2.1.2) defines a `G`-module as a finite-dimensional
`ℚ̄_ℓ`-vector space with an action of `G` that is defined over a finite extension of `ℚ_ℓ`
contained in `ℚ̄_ℓ` and continuous for the `ℓ`-adic topology. Remarque (2.1.2.1) identifies,
through the fibre functor at the chosen geometric generic point, the `ℚ̄_ℓ`-sheaves on the
generic point of the trait with these `G`-modules. Laumon works under the standing hypotheses
of his §0: the residue field `k` is perfect of characteristic `p` and `ℓ ≠ p` ((0.1), p. 134),
and `k` satisfies the finiteness condition (*) of (0.6), p. 135, which holds for finite fields.

The statement here is more general than Laumon's setting, and this extension is derived from
Library results, not taken from the source: `k` is an arbitrary field, `ℓ` an arbitrary prime,
the group is the absolute Galois group of the completion `k((1/x))` rather than that of the
henselian trait, and `infinityMonodromy` has a zero branch when the pullback is not lisse. The
module proves the two properties of `ℓ`-adic representations that the Library uses for
Laumon's `G`-modules, for the representation `infinityMonodromy k ℓ K n`:

- `IsLadicContinuous ℓ`: the action map to `End_E` is continuous for the Krull topology and the
  module topology of `End_E` (`Langlands.Correspondence.HenniartLadicClasses`);
- `IsLadicDefinedOverFiniteExtension ℓ`: in one basis, all matrix entries of all group elements
  lie in a common finite extension of `ℚ_ℓ` inside `E`.

## Statement

`InfinityMonodromyLadicStatement : Prop` (universe `u` of `k`): for every field `k`, every prime
`ℓ` (`[Fact ℓ.Prime]`), every `K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧` and
every `n : ℤ`,

`IsLadicContinuous ℓ (infinityMonodromy k ℓ K n) ∧
  IsLadicDefinedOverFiniteExtension ℓ (infinityMonodromy k ℓ K n)`.

No finiteness of `k` and no condition relating `ℓ` to the characteristic of `k` is needed.

## Proof

- `compactSpace_laurentSeriesGalois`: `Gal(k((1/x))^sep/k((1/x)))` is compact, transported from the
  compact automorphism group along the homeomorphism `fieldGaloisToAut_isHomeomorph`.
- `isLadicContinuous_infinityMonodromy`: unfold `infinityMonodromy`. If the pullback `G` of `𝓗ⁿK`
  to the henselian end is lisse, `endCompletionMonodromyEquiv k ℓ G`
  (`Langlands.Correspondence.Laumon.CompletionLisse`) identifies the restricted monodromy with
  the monodromy representation of the pullback of `G` to `Spec k((1/x))`, which is continuous by
  `isLadicContinuous_fieldMonodromyRepresentation` (since `fieldGaloisToAut` is continuous);
  continuity transports along the equivalence by `IsLadicContinuous.of_equiv`. Otherwise the
  representation is trivial and every coefficient function is constant.
- `isLadicDefinedOverFiniteExtension_infinityMonodromy`: a continuous representation of a compact
  group has a finite model (`IsLadicContinuous.isLadicDefinedOverFiniteExtension`, from
  `Langlands.Correspondence.HenniartLadicTransport`).
- `infinityMonodromy_ladic : InfinityMonodromyLadicStatement` pairs the two.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (0.1), p. 134, and (0.6), p. 135 (standing
  hypotheses); (2.1.1), p. 151 (the henselian trait and its groups); (2.1.2) and
  Remarque (2.1.2.1), p. 152 (`G`-modules: continuity and a finite coefficient field; sheaves on
  the generic point as `G`-modules).
