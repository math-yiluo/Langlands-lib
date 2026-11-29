# Proof of the induced Schwartz character comparisons of VIII.2.2

Lean module:
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetryProof`.

The theorem
`Langlands.HarishChandraSchwartz.RationalSemistandard.semistandardInducedCharacterSymmetry`
proves the proposition `SemistandardInducedCharacterSymmetryStatement` of
`RationalSemistandardFourierCharacterSymmetry`. That proposition states three identities of
Waldspurger VIII.2.2 for the character `semistandardInducedSchwartzCharacter`. This character
is the trace of the finite-rank Schwartz action of the normalized induction
`i_P^G(A) = (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj`
of a square-integrable irreducible admissible representation `A` of the Levi `levi p`, for
every semistandard index `p`. The three identities are proved separately as
`semistandardInducedCharacterCheck`, `semistandardInducedCharacterConj` and
`semistandardInducedCharacterTwist`. All hypotheses are those of the statement: the actual
left invariant measure `muG`, the Schwartz weights `rationalXi` and `rationalHeight`, the
square-integrability `hsw` and the temperedness input `hT`. The statement takes no right
invariance or inversion invariance of `muG`; the proof derives both from the hypotheses.

Each identity follows the same pattern. An equivalence of `G`-representations is built
between a transform of `i_P^G(A)` and `i_P^G(B)`. A general identity of
`SchwartzCharacterSymmetry` then turns it into a character identity. Finally the test
functions are compared pointwise, with `λ(g)h(x) = h(g⁻¹ x)` and `ˇh(x) = h(x⁻¹)` (the
operators `Space.translate _ 1 g` and `Space.check`).

## Induction lemmas

- `Induction.conjSmoothInducedEquiv`: the conjugate representation of a smooth induction
  `smoothInduced P σ` is equivalent to `smoothInduced P (ConjSpace.rep σ)`. Both sides consist
  of the same functions: a function with values in `V`, regarded with values in the conjugate
  space. Equivariance and smoothness are unchanged, and the map is the identity on
  functions.
- `Aubert.General.conjInducingEquiv`: an equivalence `Ā ≅ B` of Levi representations gives an
  equivalence between the conjugate of the inducing representation
  `q ↦ δ_P(q)^{1/2} A(m(q))` and the inducing representation of `B`. The half modulus
  `HaarModulus.closedHalfCharacter` is the complex character of a real character, so it is
  fixed by complex conjugation.
- `Aubert.General.conjNormalizedInductionEquiv` composes the two with
  `Induction.smoothInducedEquiv`: the conjugate of `i_P^G(A)` is equivalent to `i_P^G(B)`
  when `Ā ≅ B`.

## The measure

`isMulRightInvariant_of_squareIntegrableWeight` shows that `muG` is right invariant, and
`isInvInvariant_of_squareIntegrableWeight` shows that it is invariant under inversion. By
`rationalL2Weights`, `hsw` gives `L2Weights` for the continuous weights `rationalXi` and
`rationalHeight` (`continuous_rationalXi`, `continuous_rationalHeight`). Then
`L2Weights.isFiniteMeasureOnCompacts` makes `muG` finite on compact sets. The rational points
of the connected reductive group `G` are unimodular: `ambient_modularCharacter hG` states that
`Measure.modularCharacter` is trivial. So `isMulRightInvariant_of_modularCharacter_eq_one`
and `isInvInvariant_of_modularCharacter_eq_one` apply to the left invariant `muG`. The check
identity needs both invariances.

## The three identities

**Check.** Let `e₀ : A^∨ ≅ B`. The compact-picture duality `CompactInduction.integralDualEquiv`
(module `Langlands.Representation.Plancherel.CompactNormalizedInductionDuality`) gives an
equivalence between the smooth contragredient of `i_P^G(A)` and `i_P^G(A^∨)`. Its inputs are
the compact datum `d p`, the ambient unimodularity `ambient_modularCharacter hG`, the modular
character `rationalSemistandardModularNormalization hG hi p` and the square-integrability of
`A`. Composing with `normalizedInductionEquivOfEquiv` of `e₀` gives an equivalence `E` with
`i_P^G(B)`. Pointwise,
`λ(g⁻¹)(ˇf) = Space.translate ht g⁻¹ g⁻¹ (ˇ(λ(g) f))`: both sides send `x` to `f(x⁻¹ g⁻¹)`.
`schwartzCharacter_translate_conj` removes the conjugation by `g⁻¹`; it needs the right
invariance of `muG`. Then `schwartzCharacter_smoothContragredient`, applied to `E` and
`ˇ(λ(g) f)`, gives `char_A(ˇ(λ(g) f)) = char_B(λ(g) f)`.

**Conjugation.** Let `e₀ : Ā ≅ B`, and let `E := conjNormalizedInductionEquiv` of `e₀`. The
test function `λ(g)(ˇf̄)` is the pointwise conjugate of `λ(g)(ˇf)`, so
`schwartzCharacter_conj` applied to `E` gives
`char_B(λ(g)(ˇf̄)) = conj (char_A(λ(g)(ˇf)))`.

**Twist.** Let `χ` be a unitary unramified character of `G` and `e₀ : χ|_M ⊗ A ≅ B`.

1. The kernel of `χ` is open. It contains the common norm kernel
   `Plancherel.rationalCommonNormKernel G`, on which `χ` is trivial
   (`rationalUnitaryUnramified_eq_one_of_mem`) and which is open
   (`Plancherel.isOpen_rationalCommonNormKernel`). So `χ` is a smooth character `χs`.
2. The radical `radical p` lies in the kernel. The parabolic structure
   `p.isParabolicWithLeviAndRadical` presents `radical p` as the image of the rational points
   of a unipotent group under a morphism to `G`. Such an image lies in the common norm kernel
   (`RepresentedParabolic.map_mem_rationalCommonNormKernel_of_isUnipotent`).
3. `normalizedInductionCharacterTwistEquiv` gives `χ ⊗ i_P^G(A) ≅ i_P^G(χ|_M ⊗ A)`. Composed
   with `normalizedInductionEquivOfEquiv` of `e₀`, this gives an equivalence `E` with
   `i_P^G(B)`.
4. `schwartzCharacter_twist` applied to `E` gives `char_B(h) = char_A(h χ)` for
   `h = λ(g)(ˇ(f χ))`, where `f χ` is `rationalSchwartzUnitaryTwist`, of value `f(x) χ(x)`
   (`rationalSchwartzUnitaryTwist_apply`). Pointwise
   `h(x) χ(x) = f(x⁻¹ g) χ(x⁻¹ g) χ(x) = χ(g) f(x⁻¹ g)`, because `ℂˣ` is commutative, so
   `h χ = χ(g) λ(g)(ˇf)`. Linearity of the character gives
   `χ(g) char_A(λ(g)(ˇf)) = char_B(λ(g)(ˇ(f χ)))`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, VIII.2.2 (printed p. 322), with
the character `θ_π` of III.7 (printed p. 273).
[doi:10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082).
