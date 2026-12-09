# Semiabelian reduction from unipotent inertia

Module `Langlands.AbelianScheme.UnipotentInertiaSemiabelianReductionProof`.
The theorem `Langlands.AbelianScheme.unipotentInertiaSemiabelianReduction`
proves `Langlands.AbelianScheme.UnipotentInertiaSemiabelianReductionStatement`
in every universe `u`, the direction from unipotent inertia to semiabelian
reduction of Grothendieck's Galois criterion over a discrete valuation ring.
Let `V` be a discrete valuation ring with fraction field `K`, let `B` be an
abelian variety over `K` with Néron model `N` over `V`, and let `ℓ` be a
prime invertible in `V`. Suppose that for every strictly Henselian discrete
valuation ring `W` with a local homomorphism `V → W` under which the maximal
ideal of `V` generates that of `W`, and every fraction field `L` of `W` over
`K`, each element of the finite étale fundamental group of `Spec L` acts
unipotently on the rational `ℓ`-adic Tate module of the base change of `B`
to `L`. Then the identity component of the geometric special fibre of `N` is
an extension of an abelian variety by a split torus
(`N.HasGeometricSemiabelianReduction`). The exact quantifiers are those of
`Langlands/AbelianScheme/UnipotentInertiaSemiabelianReductionStatement.lean`.

## Implemented proof

The proof is one application of `unipotentInertiaStrictHenselianReduction`
(`Langlands/AbelianScheme/UnipotentInertiaStrictHenselianReduction.lean`),
which proves the implication

```text
StrictHenselianUnipotentInertiaSemiabelianStatement.{u} →
  NeronModelRamificationIndexOneBaseChangeStatement.{u} →
    CommutativeAlgebra.UnramifiedStrictHenselianDvrExtensionStatement.{u} →
      UnipotentInertiaSemiabelianReductionStatement.{u}
```

to three theorems, in this order:

- `strictHenselianUnipotentInertiaSemiabelian`
  ([StrictHenselianUnipotentInertiaSemiabelianProof.md](StrictHenselianUnipotentInertiaSemiabelianProof.md)):
  the Galois criterion over a strictly Henselian discrete valuation ring;
- `neronModelRamificationIndexOneBaseChange`
  (`Langlands/AbelianScheme/NeronModelRamificationIndexOneBaseChange.lean`):
  the base change of a Néron model of an abelian variety along a local
  extension of discrete valuation rings of ramification index one with
  separable algebraic residue extension has the Néron property;
- `Langlands.CommutativeAlgebra.unramifiedStrictHenselianDvrExtension`
  (`Langlands/CommutativeAlgebra/UnramifiedStrictHenselianDvrExtension.lean`):
  every discrete valuation ring `V` has a local homomorphism to a strictly
  Henselian discrete valuation ring `W` under which the maximal ideal of `V`
  generates that of `W`, with separable algebraic residue extension.

All four declarations are at the same universe `u`.

The reduction argues as follows. The third theorem gives an extension `W`
of `V`; the homomorphism `V → W` is injective, so the fraction field `L` of
`W` is an extension of `K` compatible with `V → W`. By the second theorem
the base change of `N` to `W` is a Néron model of the base change of `B` to
`L`. The hypothesis of the statement at `W` and `L` is the hypothesis of the
first theorem for that abelian variety, so its Néron model over `W` has
semiabelian geometric special identity component. The residue field of `W`
is algebraic over that of `V`, so the algebraic closures of the two residue
fields are isomorphic, and
`NeronModel.hasGeometricSemiabelianReduction_of_baseChange`
(`Langlands/AbelianScheme/GeometricSemiabelianReductionDescent.lean`)
transports the presentation of the identity component as an extension of an
abelian variety by a split torus back to the geometric special fibre of
`N`.

## Relation to the sources

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture
Notes in Mathematics 288, 1972, pp. 313–523, registered as
`grothendieck-1972-sga7-i-printed-scan`): Proposition 3.5 (printed p. 350)
is the Galois criterion of semistable reduction for a trait, with the
inertia group computed after passage to the henselization, and
Corollaire 3.8 (printed p. 353) adds to its equivalent conditions the
unipotence of the action of the inertia group on the Tate module; the
statement proved here is the implication (vi) ⇒ (i) of 3.8. Number 3.4.0 of
the same exposé (printed p. 349) reduces the notion of semistable reduction
to a strictly local trait, because the formation of the Néron model commutes
with base change to the henselization or the strict henselization; this is
the step that `unipotentInertiaStrictHenselianReduction` formalizes. Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, state the criterion in §7.4,
Theorem 6 (printed p. 184), with a reference to SGA 7 IX 3.5, after fixing
on printed p. 183 the inertia group `I = Gal(K_s/K^sh)`, where `K^sh` is the
fraction field of the strict henselization `V^sh` of `V`; the compatibility
of Néron models with extensions of ramification index one is §7.2,
Theorem 1 (ii) and Corollary 2 there (printed pp. 176–177).

The source hypothesis is the Lean hypothesis at `W = V^sh` and
`L = Frac(V^sh)`, where the finite étale fundamental group of `L` is the
inertia group `I`. For a general `W` allowed by the statement, the
hypothesis tests the action on the Tate module of the fundamental group of
the fraction field of that `W`, which need not be isomorphic to `I` (the
residue extension of `W` over `V` is not required to be algebraic). The
proof uses the hypothesis at a single extension `W`, supplied by
`unramifiedStrictHenselianDvrExtension`, whose residue field is a separable
algebraic extension of that of `V`.
