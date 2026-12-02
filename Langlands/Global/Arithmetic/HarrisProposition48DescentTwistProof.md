# The twist of a descent to the hypotheses of Theorem 1.2: proof without cyclic descent

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentTwistProof`.

## Result

### `Langlands.Global.Harris.proposition48DescentTheorem12Twist`

```
theorem proposition48DescentTheorem12Twist :
    Proposition48DescentTheorem12TwistStatement.{uF, uV}
```

The theorem proves `Proposition48DescentTheorem12TwistStatement`
(`Langlands/Global/Arithmetic/HarrisProposition48DescentMultiplicityReduction.lean`) at its
universe parameters `uF` and `uV`, with no premise. The statement is the following. Let `Q`
be a problem of Harris's Proposition 4.8 with `Q.IsAuxiliaryValid` and `Q.IsSpaced`, and `D`
an intermediate field of `Q.L/Q.E` with `Q.IsPrimeCyclicStep D` and a single Mackey class
(`Nat.card (Q.MackeyIndex D) = 1`) that is a CM field. Let `S` be a cuspidal realization of
rank `r + 1`, `r ≥ 1`, over `D` with unitary central character whose class is conjugate
self-dual, is a Mackey constituent of the trivial class (`Q.IsMackeyConstituent D 1`) and is
stable under `Gal(D/Q.E)`. Suppose that every cuspidal class over `Q.E` of which `S` is a
weak base change has regular highest weight and a supercuspidal component at `Q.Ps.v`, and
let `φ` be a twisting character of `Q.E` (`IsHenniartTwistingCharacter φ`). Then for every
cuspidal realization `S₀` over `Q.E` of which `S` is a weak base change there are a Hecke
character `ψ` of `Q.E` of finite order and a cuspidal realization `T₀` over `Q.E` with
`IsDeterminantMultiple ψ S₀.realization T₀.realization` whose class is conjugate self-dual,
of regular highest weight and supercuspidal at `Q.Ps.v`.

The module `HarrisProposition48DescentTwistReductionProof` proves the same statement from the
premise `CyclicStableDescentTCStatement` (Arthur–Clozel, Lemma III.6.3), of which it uses one
consequence: two cuspidal classes over `Q.E` with the common weak base change `S` differ by
the twist by a character trivial on the norms from `D`. The present proof takes that
consequence from the cyclic cuspidal fibre theorem `cyclicCuspidalFiber`
(Arthur–Clozel, Theorem III.3.1), which the Library proves, and is otherwise the same.

## The proof

The proof follows Harris (1998), proof of Lemma 1.6, which Henniart (2001), §5.9, cites for
this step. Take the data of the statement. The extension `D/Q.E` is Galois with cyclic Galois
group (the first two parts of `Q.IsPrimeCyclicStep D`).

1. **The conjugate contragredient is a descent.** `cuspidalContragredientExistence`
   (`Langlands/Automorphic/CuspidalContragredientExistenceProof.lean`) gives a cuspidal
   realization `Sdual` over `Q.E` with `Sdual.realization.IsContragredientOf S₀.realization`.
   Since `S` is conjugate self-dual, `weakBaseChangeConjugateDualDescent`
   (`Langlands/Global/Arithmetic/HarrisWeakBaseChangeConjugateDualDescentProof.lean`, at the
   universes `0, 0, uV, uV`) shows that `S` is a weak base change of `Sdual.complexConj`
   too.
2. **The two descents differ by a character trivial on norms.**
   `CyclicStableDescentReduction.exists_sameResidueDegreePowers`
   (`Langlands/Automorphic/Unramified/CyclicStableDescentReductionProof.lean`) takes the two
   weak base change relations of step 1 and the hypothesis and gives spectral systems `s` of
   the class of `S₀` and `s'` of the class of `Sdual.complexConj` with the same
   residue-degree powers for `D/Q.E` (`SpectralSystem.SameResidueDegreePowers D s s'`): at
   almost every finite place `v` of `Q.E`, the eigenvalues of `s` and of `s'` at `v` have
   the same `f`-th powers for the residue degree `f` of every place of `D` above `v`.
   `cyclicCuspidalFiber` (`Langlands/Automorphic/Unramified/CyclicCuspidalFiberProof.lean`, at
   the universes `0, 0, uV, uV`), applied to the cyclic extension `D/Q.E`, then gives a Hecke
   character `χ` of `Q.E`, trivial on the idele-class norms from `D`, with
   `IsoClass.IsFiniteOrderDeterminantTwist χ` from the class of `S₀` to the class of
   `Sdual.complexConj`.
3. **The correcting character.** `cmNormKernelRealFactor`
   (`Langlands/Global/Arithmetic/HarrisCMNormKernelRealFactorProof.lean`), for the CM field
   `Q.E` and its cyclic CM extension `D`, writes `χ = η₀ ∘ N` for a finite-order character
   `η₀` of the maximal totally real subfield of `Q.E`, trivial at infinity, and `N` the
   idele-class norm. `cmFiniteRealCharacterExtension`
   (`Langlands/Global/Arithmetic/HarrisCMFiniteRealCharacterExtensionProof.lean`) gives a
   finite-order character `α` of `Q.E` with `α · αᶜ = η₀ ∘ N`. Hence `Sdual.complexConj` is
   the twist of `S₀` by `α · αᶜ`.
4. **The twist.** The witnesses are `ψ = α` and `T₀ = S₀.determinantTwist α hα`
   (`CuspidalOperatorRealization.determinantTwist`), where `hα` is the proof from step 3
   that `α` has finite order; it also gives the finite-order clause.
   - `OperatorRealization.isDeterminantMultiple_determinantTwist`
     (`Langlands/Automorphic/HeckeDeterminantTwistStatement.lean`) gives
     `IsDeterminantMultiple α S₀.realization T₀.realization`.
   - Conjugate self-duality: `OperatorRealization.determinantTwist_isConjugateSelfDual`
     (`Langlands/Global/Arithmetic/HarrisFiniteCharacterCorrectionProof.lean`) applies to the
     contragredient `Sdual` and the twist of step 3, and
     `CuspidalOperatorRealization.isoClass_isConjugateSelfDual_iff` passes to the class.
   - Regular highest weight: the class of `S₀` has it by the hypothesis on the classes of
     which `S` is a weak base change, and
     `OperatorRealization.determinantTwist_hasRegularHighestWeight`
     (`Langlands/Global/Arithmetic/HarrisProposition48DescentTwistReductionProof.lean`)
     carries it to `T₀`, through
     `CuspidalOperatorRealization.isoClass_hasRegularHighestWeight_iff`.
   - Supercuspidal at `Q.Ps.v`: the class of `S₀` has a supercuspidal component there by
     the same hypothesis; `IsoClass.hasSupercuspidalComponent_iff` gives a presentation `P`
     of `S₀` with supercuspidal local component at `Q.Ps.v`, and
     `CuspidalSpectralPresentation.determinantTwist_localComponent_isSupercuspidal` shows
     that the twisted presentation `P.determinantTwist α hα` of `T₀` has a supercuspidal
     local component there.

The proof does not use the following hypotheses of the statement: `Q.IsAuxiliaryValid`,
`Q.IsSpaced`, the count of Mackey classes, `1 ≤ r`, the unitary central character of `S`,
the Mackey constituent property of `S`, the stability of `S` under `Gal(D/Q.E)`, and the
twisting character `φ` with its property `IsHenniartTwistingCharacter φ`. In Henniart
(2001), §5.11, the twist by the norm pullback of `φ` serves to make the twist algebraic at
infinity in even rank; here every class of which `S` is a weak base change has regular
highest weight by hypothesis, and a finite-order twist keeps it.

## Relation to the sources

- Harris (1998), proof of Lemma 1.6 (printed pp. 188–189): the descents of `π^u` are the
  twists of one of them by the powers of a faithful character `ξ` of the cyclic Galois
  group; base change commutes with complex conjugation and the contragredient, so
  `π̌ ∘ c` is again a descent of the conjugate self-dual `π^u` (step 1) and
  `π̌ ∘ c ≅ π ⊗ (η ∘ det)` with `η` a power of `ξ` (step 2, where the character is only
  known to be trivial on norms); `η = η₀ ∘ N_{E/E₀}` with `η₀` finite and trivial at the
  archimedean places of `E₀` (step 3, `cmNormKernelRealFactor`); a finite character `α`
  restricting to `η₀` (step 3, `cmFiniteRealCharacterExtension`); and
  `π₁ = π ⊗ (α ∘ det)` satisfies `π̌₁ ∘ c ≅ π₁` by the identity
  `α(a) · α(aᶜ) = η₀(N_{E/E₀}(a))`, and is still regular and satisfies the local condition
  at the given place (step 4).
- Henniart (2001), §5.9 (printed pp. 180–181): the descent `Π` of `Π_{j+1}` is, by Harris's
  proof of Lemma 1.6, the twist by a finite-order character `μ` of a `Π′` with
  `Π′ ∘ c ≅ Π′^∨`; §5.11 (printed p. 182) adds the twist by `φ` in even rank.
- Arthur and Clozel (1989), Chapter III, Theorem 3.1 (printed p. 201), in the form
  `CyclicCuspidalFiberStatement` proved by `cyclicCuspidalFiber`: for a cyclic extension,
  two cuspidal classes over the base whose spectral systems have the same residue-degree
  powers differ by the twist by a character trivial on norms. Harris takes the description
  of the descents from the theory of base change (Arthur–Clozel, Theorem III.4.2(d) and
  Lemma III.6.3); the proof here needs of it only this consequence of Theorem III.3.1, and
  no existence of a descent.
