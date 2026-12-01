# The twist of a descent to the hypotheses of Theorem 1.2, from cyclic stable descent

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentTwistReductionStatement`.
One Prop-valued definition; nothing is proved here.

## Statement

### `Proposition48DescentTheorem12TwistReductionStatement.{uF, uV}`

```
CyclicStableDescentTCStatement.{0, 0, uV, uV} →
  Proposition48DescentTheorem12TwistStatement.{uF, uV}
```

- `CyclicStableDescentTCStatement`
  (`Langlands/Automorphic/Unramified/CyclicTransferInputsTCStatement.lean`) is
  the totally complex form of Arthur–Clozel, Lemma III.6.3 and III.4.2(d) in
  prime degree: for `D/E` cyclic with generator `σ`, `E` totally complex, and a
  character `η` of `E` with norm kernel `D`, a unitary cuspidal class over `D`
  stable under `σ` is the weak base change of a cuspidal class `c` over `E`, its
  weak descents are exactly the twists `c ⊗ (η^i ∘ det)` with `i < [D : E]`, and
  these twists are pairwise distinct.
- `Proposition48DescentTheorem12TwistStatement`
  (`Langlands/Global/Arithmetic/HarrisProposition48DescentMultiplicityReduction.lean`)
  is the named input of the descent step of Proposition 4.8 that twists a
  descent into the hypotheses of Theorem 1.2 with multiplicity: for a problem
  `Q` with valid auxiliary data and spaced character, a prime cyclic step
  `Q.E ⊆ D` with one Mackey class, and a stable, conjugate self-dual Mackey
  constituent `S` over `D` with unitary central character, all of whose weak
  descents have regular highest weight and a supercuspidal component at the
  auxiliary place `Q.Ps.v`, every weak descent `S₀` of `S` has the following
  twist. There are a Hecke character `ψ` of `Q.E` of finite order
  (`ψ.HasFiniteOrder`) and a determinant twist `T₀ = S₀ ⊗ (ψ ∘ det)`
  (`OperatorRealization.IsDeterminantMultiple ψ`). The representation `T₀` is
  conjugate self-dual, has regular highest weight and is supercuspidal at
  `Q.Ps.v`. The character `ψ` is the finite Hecke character `α` of Harris
  (1998), proof of Lemma 1.6.
  The target also takes, as a hypothesis, a supplied Hecke character `φ` of
  `Q.E` with `IsHenniartTwistingCharacter φ` (Henniart 2001, §5.12); its
  existential witnesses are only `ψ` and `T₀`. The argument below constructs
  `ψ` and `T₀` from the hypotheses on the descents and does not use `φ`.

The universe parameters `0, 0` of the premise are those of `Q.E` and `D`, which
are fields in `Type`; `uV, uV` are the carrier universes of the weak base change
used in the target.

## The argument

The argument is Harris (1998), proof of Lemma 1.6, as used by Henniart (2001),
§5.9. Fix the data of the target and a weak descent `S₀` of `S`. The extension
`D/Q.E` is Galois and cyclic of prime degree (`Q.IsPrimeCyclicStep D`); pick a
generator `σ` of its Galois group.

1. **The fibre of descents.** The Library's `cyclicNormKernelCharacter`
   (`Langlands/Global/Arithmetic/CyclicNormKernelCharacterProof.lean`) gives a
   character `η` of `Q.E` with norm kernel `D`; it has order `[D : Q.E]`, and
   every power of it is trivial on norms from `D`. The premise, applied to `S`
   (stable under `σ` by hypothesis, unitary central character by hypothesis),
   gives a class `c` whose twists `c ⊗ η^i` are exactly the weak descents of
   `S`.
2. **The conjugate contragredient is a descent.** `cuspidalContragredientExistence`
   (`Langlands/Automorphic/CuspidalContragredientExistenceProof.lean`) gives a
   cuspidal realization `Sdual` of the contragredient of `S₀`.
   `weakBaseChangeConjugateDualDescent`
   (`Langlands/Global/Arithmetic/HarrisWeakBaseChangeConjugateDualDescentProof.lean`)
   shows that the complex conjugate of `Sdual` is again a weak descent of the
   conjugate self-dual `S`. By step 1 both `S₀` and `Sdual.complexConj` are
   twists of `c` by powers of `η`, so `Sdual.complexConj ≅ S₀ ⊗ (η^k ∘ det)` for
   some `k`.
3. **The correcting character.** `η^k` is trivial on norms from the CM cyclic
   extension `D`, so `cmNormKernelRealFactor`
   (`Langlands/Global/Arithmetic/HarrisCMNormKernelRealFactorProof.lean`) writes
   it as `η₀ ∘ N_{Q.E/Q.E⁺}` for a finite-order character `η₀` of the maximal
   totally real subfield, trivial at infinity. `cmFiniteRealCharacterExtension`
   (`Langlands/Global/Arithmetic/HarrisCMFiniteRealCharacterExtensionProof.lean`)
   gives a finite-order character `α` of `Q.E` with `α · (α ∘ c) = η₀ ∘ N`,
   that is `α · αᶜ = η^k`.
4. **The twist.** Put `ψ = α` and `T₀ = S₀ ⊗ (α ∘ det)`
   (`CuspidalOperatorRealization.determinantTwist`).
   - `α` has finite order by step 3, which is the clause `ψ.HasFiniteOrder`
     of the conclusion.
   - `IsDeterminantMultiple α S₀ T₀` is `isDeterminantMultiple_determinantTwist`
     (`Langlands/Automorphic/HeckeDeterminantTwistStatement.lean`).
   - Conjugate self-duality: `Sdual.complexConj ≅ S₀ ⊗ ((α · αᶜ) ∘ det)`, so
     `OperatorRealization.determinantTwist_isConjugateSelfDual`
     (`Langlands/Global/Arithmetic/HarrisFiniteCharacterCorrectionProof.lean`)
     applies. It needs no unitarity.
   - Regular highest weight: `S₀` is a weak descent of `S`, so it has regular
     highest weight by hypothesis. A twist by a finite-order character does not
     change the infinitesimal character, by the argument of
     `OperatorRealization.determinantTwist_isRegularAlgebraic` (same file), so
     `T₀` has the same regular highest weight.
   - Supercuspidal at `Q.Ps.v`: `S₀` has a presentation with a supercuspidal
     component there (hypothesis), and
     `CuspidalSpectralPresentation.determinantTwist_localComponent_isSupercuspidal`
     (same file) keeps it supercuspidal in the twisted presentation.

The character `α` here is Harris's correcting character `α` in the proof of
Lemma 1.6, where `π₁ = π ⊗ (α ∘ det)` is conjugate self-dual because
`α(a) · α(aᶜ) = η₀(N(a))`. In Henniart (2001), §5.9, the descent `Π` is written
as the twist by `μ` of a conjugate self-dual `Π′`, so the twist from `Π` back to
`Π′` is by `μ⁻¹`, which plays the role of `α`. Either way the correction has
finite order, so the regular highest weight of the descents carries over.
Henniart (2001), §5.11, applies a further twist by the norm pullback of `φ`, in
even rank, to obtain algebraicity in his normalization; under the hypothesis
that every descent has regular highest weight that extra twist is not needed,
which is why the argument leaves `φ` unused.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), Lemma 1.6 and its proof (printed
  pp. 188–189).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §§5.9 and 5.11 (printed pp. 180–182).
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced
  theory of the trace formula*, Ann. of Math. Stud. 120 (1989), Lemma III.6.3,
  through `CyclicStableDescentTCStatement`.
