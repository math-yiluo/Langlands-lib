# The twist of a descent to the hypotheses of Theorem 1.2: proof

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentTwistReductionProof`.

## Results

### `Langlands.Global.Harris.proposition48DescentTheorem12TwistReduction`

```
theorem proposition48DescentTheorem12TwistReduction :
    Proposition48DescentTheorem12TwistReductionStatement.{uF, uV}
```

The totally complex cyclic stable descent `CyclicStableDescentTCStatement.{0, 0, uV, uV}`
(Arthur–Clozel, Lemma III.6.3) implies `Proposition48DescentTheorem12TwistStatement.{uF, uV}`:
a weak descent `S₀` over `Q.E` of a stable, conjugate self-dual Mackey constituent `S` over
`D` with unitary central character, all of whose weak descents have regular highest weight
and a supercuspidal component at `Q.Ps.v`, has a determinant twist `T₀ = S₀ ⊗ (α ∘ det)`,
for a finite-order Hecke character `α` of `Q.E`, that is conjugate self-dual, of regular
highest weight and supercuspidal at `Q.Ps.v`. The statement is in
`Langlands/Global/Arithmetic/HarrisProposition48DescentTwistReductionStatement.lean`; the
theorem keeps its universe parameters `uF` and `uV` and adds no hypothesis.

### `Langlands.Automorphic.OperatorRealization.determinantTwist_hasRegularHighestWeight`

```
theorem OperatorRealization.determinantTwist_hasRegularHighestWeight {n : ℕ}
    {S : OperatorRealization F n} (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (hS : S.HasRegularHighestWeight) : (S.determinantTwist χ hχ).HasRegularHighestWeight
```

For a number field `F` in any universe: the actual twist of a full operator realization by
`χ ∘ det`, `χ` of finite order, has regular highest weight at infinity when the realization
has. The twist does not change the action of the enveloping algebra at infinity
(`OperatorRealization.determinantTwistEquiv_differential`), so the twisted realization has
the same infinitesimal character, and the same regular highest weight. This is the argument
of `OperatorRealization.determinantTwist_isRegularAlgebraic`
(`Langlands/Global/Arithmetic/HarrisFiniteCharacterCorrectionProof.lean`), applied to
`HasRegularHighestWeight` (`Langlands/Automorphic/RegularHighestWeight.lean`) in place of
Clozel's regular algebraic type.

## The proof

The proof follows Harris (1998), proof of Lemma 1.6, which Henniart (2001), §5.9, cites for
this step. Take the data of `Proposition48DescentTheorem12TwistStatement`: the problem `Q`, the
intermediate field `D` with `Q.IsPrimeCyclicStep D`, the constituent `S` over `D` and the weak
descent `S₀` of `S`. The extension `D/Q.E` is Galois with cyclic Galois group (the first two
parts of `Q.IsPrimeCyclicStep D`).

1. **The fibre of descents.** `HeckeCharacter.cyclicNormKernelCharacter`
   (`Langlands/Global/Arithmetic/CyclicNormKernelCharacterProof.lean`) gives a Hecke
   character `η` of `Q.E` with norm kernel `D`, and `IsCyclic.exists_generator` a generator
   `σ` of `Gal(D/Q.E)`. The premise, applied to `Q.E`, `D`, `σ`, `η` and `S` (stable under
   `σ` and with unitary central character by hypothesis), gives a class `c` over `Q.E` such
   that the weak descents of `S` are exactly the classes `IsFiniteOrderDeterminantTwist (η^i)`
   of `c` with `i < [D : Q.E]`. Only this description of the fibre is used; the existence of
   the twists and their distinctness are not.
2. **The conjugate contragredient is a descent.** `cuspidalContragredientExistence`
   (`Langlands/Automorphic/CuspidalContragredientExistenceProof.lean`) gives a cuspidal
   realization `Sdual` over `Q.E` with `Sdual.realization.IsContragredientOf S₀.realization`.
   Since `S` is conjugate self-dual, `weakBaseChangeConjugateDualDescent`
   (`Langlands/Global/Arithmetic/HarrisWeakBaseChangeConjugateDualDescentProof.lean`, at the
   universes `0, 0, uV, uV`) shows that `Sdual.complexConj` is again a weak descent of `S`.
3. **The two descents differ by a character trivial on norms.** By step 1, `S₀` is the twist
   of `c` by `η^i` and `Sdual.complexConj` the twist of `c` by `η^j`, for some exponents `i`
   and `j`. Composing the inverse of the first twist with the second
   (`IsoClass.IsFiniteOrderDeterminantTwist.symm` and `.trans`) shows that
   `Sdual.complexConj` is the twist of `S₀` by `χ = (η^i)⁻¹ · η^j`. The character `χ` is
   trivial on the idele-class norms from `D`, because `η` is
   (`HeckeCharacter.HasNormKernel.isTrivialOnNorm`).
4. **The correcting character.** `cmNormKernelRealFactor`
   (`Langlands/Global/Arithmetic/HarrisCMNormKernelRealFactorProof.lean`), for the CM field
   `Q.E` and its cyclic CM extension `D`, writes `χ = η₀ ∘ N` for a finite-order character
   `η₀` of the maximal totally real subfield of `Q.E`, trivial at infinity, and `N` the
   idele-class norm. `cmFiniteRealCharacterExtension`
   (`Langlands/Global/Arithmetic/HarrisCMFiniteRealCharacterExtensionProof.lean`) gives a
   finite-order character `α` of `Q.E` with `α · αᶜ = η₀ ∘ N`. Hence `Sdual.complexConj` is
   the twist of `S₀` by `α · αᶜ`.
5. **The twist.** The witnesses are `ψ = α` and
   `T₀ = S₀.determinantTwist α hα` (`CuspidalOperatorRealization.determinantTwist`). The same witness `hα` from step 4 supplies the finite-order clause.
   - `OperatorRealization.isDeterminantMultiple_determinantTwist`
     (`Langlands/Automorphic/HeckeDeterminantTwistStatement.lean`) gives
     `IsDeterminantMultiple α S₀.realization T₀.realization`.
   - Conjugate self-duality: `OperatorRealization.determinantTwist_isConjugateSelfDual`
     (`Langlands/Global/Arithmetic/HarrisFiniteCharacterCorrectionProof.lean`) applies to the
     contragredient `Sdual` and the twist of step 4, and
     `CuspidalOperatorRealization.isoClass_isConjugateSelfDual_iff` passes to the class.
   - Regular highest weight: `S₀` has it, being a weak descent of `S` (hypothesis on the
     descents), and `OperatorRealization.determinantTwist_hasRegularHighestWeight` above
     carries it to `T₀`, through `CuspidalOperatorRealization.isoClass_hasRegularHighestWeight_iff`.
   - Supercuspidal at `Q.Ps.v`: `S₀` has a supercuspidal component there (hypothesis on the
     descents); `IsoClass.hasSupercuspidalComponent_iff` gives a presentation `P` of `S₀` with
     supercuspidal local component at `Q.Ps.v`, and
     `CuspidalSpectralPresentation.determinantTwist_localComponent_isSupercuspidal` (same file
     as above) shows that the twisted presentation `P.determinantTwist α hα` of `T₀` has a
     supercuspidal local component there.

The proof uses neither the twisting character `φ` and its property
`IsHenniartTwistingCharacter φ`, nor the hypotheses `Q.IsAuxiliaryValid`, `Q.IsSpaced`, the
count of Mackey classes, `1 ≤ r` and the Mackey constituent property of `S`. In Henniart
(2001), §5.11, the twist by the norm pullback of `φ` serves to make the twist algebraic at
infinity in even rank; here every descent of `S` has regular highest weight by hypothesis, and
a finite-order twist keeps it.

## Relation to the sources

- Harris (1998), proof of Lemma 1.6 (printed pp. 188–189): the descents of `π^u` are the
  twists of one of them by the powers of a faithful character `ξ` of the cyclic Galois group
  (step 1); base change commutes with complex conjugation and the contragredient, so
  `π̌ ∘ c` is again a descent of the conjugate self-dual `π^u` (step 2) and
  `π̌ ∘ c ≅ π ⊗ (η ∘ det)` with `η` a power of `ξ` (step 3, where the character is
  `(η^i)⁻¹ · η^j` and is not reduced to a single power); `η = η₀ ∘ N_{E/E₀}` with `η₀` finite
  and trivial at the archimedean places of `E₀` (step 4, `cmNormKernelRealFactor`); a finite
  character `α` restricting to `η₀` (step 4, `cmFiniteRealCharacterExtension`); and
  `π₁ = π ⊗ (α ∘ det)` satisfies `π̌₁ ∘ c ≅ π₁` by the identity
  `α(a) · α(aᶜ) = η₀(N_{E/E₀}(a))`, and is still regular and satisfies the local condition at
  the given place (step 5).
- Henniart (2001), §5.9 (printed pp. 180–181): the descent `Π` of `Π_{j+1}` is, by Harris's
  proof of Lemma 1.6, the twist by a finite-order character `μ` of a `Π′` with
  `Π′ ∘ c ≅ Π′^∨`; §5.11 (printed p. 182) adds the twist by `φ` in even rank.
- Arthur and Clozel (1989), Chapter III, Lemma 6.3 (printed p. 217), through the premise
  `CyclicStableDescentTCStatement`: the fibre of cyclic descents of a stable unitary cuspidal
  class is the set of twists of one descent by the powers of `η`.
