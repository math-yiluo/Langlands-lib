# Conjugate self-dual cuspidal realizations are trivial on the split centre: proof

`Langlands.Global.Harris.conjugateSelfDualSplitCentre` proves the Library statement
`Langlands.Global.Harris.ConjugateSelfDualSplitCentreStatement`
([HarrisConjugateSquareIntegrablePairStatement](HarrisConjugateSquareIntegrablePairStatement.md#triviality-on-the-split-centre))
at its universe parameter `u`. The statement is not changed and the theorem has no
extra premise. For a CM field `E : Type u` with compact adele quotient and a cuspidal
realization `S` of `GL_{r+1}` over `E` whose class is conjugate self-dual, it proves
`CuspidalPairPoles.IsTrivialOnSplitCentre S`: every function `f` of the realization
satisfies `f(a · x) = f(x)` for the scalar matrix of every idele `a` with finite part
`1` and one positive real number `t` at all archimedean places
(`CuspidalPairPoles.IsPositiveArchimedeanScalar a`).

Write `c` for the complex conjugation of `E` acting on ideles and idele classes
(`ideleEquiv (fieldConj E)`, `ideleClassComplexConj`) and `ω` for the central
character of `S`.

## Implemented proof

The module proves three public results on the way.

- `isConjugateInverse_of_isConjugateSelfDual`: the central character `ω` of a
  conjugate self-dual cuspidal realization satisfies `ω ∘ c = ω⁻¹` on the idele
  classes (`Harris.IsConjugateInverse ω`).
- `IsConjugateInverse.centralIdeleCharacter_full`: a conjugate-inverse Hecke character
  takes the value `1` on every positive real scalar idele
  `PositiveRealIdeles.full E t`.
- `isTrivialOnSplitCentre_of_centralIdeleCharacter_full`: a cuspidal realization whose
  central character is `1` on these ideles is trivial on the split centre.

The final theorem takes `ω` from `OperatorRealization.existsUnique_hasCentralCharacter`
(applied with `S.irreducible`) and composes the three.

### `ω ∘ c = ω⁻¹`

This is the argument of the proof of `conjugateSelfDualUnitaryCentralCharacter`
(module `Langlands.Global.Arithmetic.HarrisConjugateSelfDualUnitaryCentralCharacterProof`,
steps 1–6 of its Markdown), which establishes `ω ∘ c = ω⁻¹` before deducing unitarity.
Its auxiliary lemmas are private to that module, so this module repeats them, under
the same names and with the same proofs, in the section `CentralCharacter`.

1. `CuspidalOperatorRealization.isoClass_isConjugateSelfDual_iff` gives a bilinear
   pairing `B` on the space of `S.realization` with finite invariance
   `B (π(finiteConj d) y) (π(d) x) = B y x` for every `d` in the finite adelic group,
   and with `x ↦ B (·) x` injective.
2. `exists_pairing_ne_zero`: irreducibility gives a nonzero vector, so injectivity
   gives `B y x ≠ 0` for some `y`, `x`.
3. `finiteRepresentation_scalar`, with `ofFinite_finite_scalar`: for an idele `z` of
   infinite part `1`, the finite operator of its scalar matrix acts by `ω(z)`.
4. `adelicConj_scalar` and `infPart_ideleEquiv`: `finiteConj` of the finite scalar
   matrix of `z` is the finite scalar matrix of `c z`, again of infinite part `1`.
5. `mul_eq_one_of_pairing` (with the abstract cancellation `mul_eq_one_of_bilinear`):
   invariance of `B` under the finite scalar matrix of `z` gives
   `ω(c z) ω(z) = 1` for every idele `z` of infinite part `1`.
6. `isConjugateInverse_of_mul_eq_one`: `z ↦ ω(c z) ω(z)` is a continuous homomorphism
   whose kernel is closed, contains the principal ideles (`ideleEquiv_diagonal`,
   `centralIdeleCharacter_principal`) and every local finite idele (step 5 with
   `IdeleDensity.infPart_finiteIdeleInclusion`); `IdeleDensity.eq_top_of_isClosed`
   makes it the whole idele group, which gives `ω(c q) = ω(q)⁻¹` for every idele
   class `q`.

### `ω = 1` on the positive real scalar ideles

`HeckeConjugateInverse.ideleEquiv_complexConj_positiveReal` shows that `c` fixes
`PositiveRealIdeles.full E s` for every `s ∈ ℝ_{>0}`; with `ω ∘ c = ω⁻¹` this gives
`ω(full s) = ω(full s)⁻¹`. Write `t = s · s` with `s = √t` (`NNReal.sqrt`,
`NNReal.mul_self_sqrt`). Since `PositiveRealIdeles.full E` and `ω` are homomorphisms,
`ω(full t) = ω(full s) · ω(full s) = ω(full s)⁻¹ · ω(full s) = 1`. This replaces the
connectedness argument of the statement's Markdown (a continuous `{±1}`-valued
character of `ℝ_{>0}` is trivial) by the divisibility of `ℝ_{>0}`.

### Invariance under the split centre

Let `a` be an idele with `IsPositiveArchimedeanScalar a`, with real number `t > 0`.
The private lemma `exists_eq_full_of_isPositiveArchimedeanScalar` identifies `a` with
`PositiveRealIdeles.full E t`: the finite parts are both `1`, and at every infinite
place both components have image `t` under the injective embedding
`InfinitePlace.Completion.extensionEmbedding` (`PositiveRealIdeles.extensionEmbedding_full`).
`OperatorRealization.centralCharacter_evaluate` gives
`f(a · x) = ω(a) f(x)`, and `ω(a) = 1` by the previous step. The last identity is
closed with `congrArg` and `one_mul` instead of rewriting, which keeps the proof within
the default heartbeat limit.

## Relation to the sources

The statement is derived. It is the condition on the `GL_n` source in
`Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement`, whose target is the `L²` space of the
division algebra's unit group on the quotient by the same positive scalars; Clozel
(Publ. Math. IHÉS 73 (1991), §5.2, printed pp. 134 and 136) works on the analogous
quotient `L²(G(ℚ) A_G \ G(𝔸))` for his similitude group, with `A_G = S(ℝ)⁺`. The
argument is the one of the statement's Markdown, with the square-root step above in
place of connectedness. Conjugate self-duality `π ≅ π^∨ ∘ c` is Harris, *The local
Langlands conjecture for GL(n) over a p-adic field, n < p*, Invent. Math. 134 (1998),
Theorem 1.2(ii) (printed p. 185); the relation `ω ∘ c = ω⁻¹` for the central character
is its standard consequence.
