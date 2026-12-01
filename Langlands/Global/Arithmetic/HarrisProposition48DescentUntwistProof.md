# Untwisting a weakly induced descent (Henniart 2001, §5.10)

`Langlands.Global.Harris.proposition48DescentUntwist` proves
[`Proposition48DescentUntwistStatement`](HarrisProposition48DescentMultiplicityReduction.md),
with the same universe parameters `uF, uV`, and adds no premise. The statement is one of the
named inputs of the descent step of Harris's Proposition 4.8.

## Source

G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres Bordeaux 13
(2001), §5.10, printed p. 181, last paragraph. Before §5.10, `Π` is the twist by a
finite-order character `μ` of a representation `Π′`, so `Π′` is the determinant twist of `Π`
by `μ^{−1}`. Once the characters `χ_i` are all equal to one character `χ`, Henniart notes that
`(χ μ^{−1} ∘ τ_{F_j}) ⊗ Σ_j` and `Π′` are associated. Hence `Σ_j` and
`(χ^{−1} ∘ τ_{F_j}) ⊗ Π` are associated, and he sets `Π_j = (χ^{−1} ∘ τ_{F_j}) ⊗ Π`. The
formal statement mirrors this. `S₀` plays the role of `Π` and `T₀` that of `Π′`; `ψ`
corresponds to `μ^{−1}` and `η^i` to `χ`. Weak automorphic induction of a character plays the
role of association with `Σ_j`, and the class `c` constructed below is the analogue of `Π_j`.

In the literature, a twist of a cyclic descent by a character trivial on the norms is again a
descent by J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula*, 1989, Chapter III, Lemma 6.3, printed p. 217. That lemma describes the
fibre of cyclic base change and is proved from the prime-degree theorem and transitivity. The
Lean proof does not use it. For weak base change it makes one uniform computation with the
residue degrees of places of `D` over `E` (below), and Henniart's untwisting becomes a
cancellation of characters in the comparison of Euler polynomials.

## Setting

We are given a cyclic descent `S₀` of `S` over `E`
(`IsWeakBaseChangeOf S.isoClass S₀.isoClass`), a character `η` of `E` with norm kernel `D`, a
character `ψ` and an exponent `i`, a determinant multiple `T₀ = S₀ ⊗ (ψ ∘ det)` of `S₀`, and
the hypothesis that `T₀` is a weak automorphic induction of `ξ · ((ψ η^i) ∘ N_{E'/E})`. The
published characterizations `isWeakBaseChangeOf_isoClass_iff` and
`isWeakAutomorphicInductionOf_iff`
([WeakTransfer](../../Automorphic/Unramified/WeakTransfer.md),
[WeakAutomorphicInduction](../../Automorphic/WeakAutomorphicInduction.md)) give presentations
`P₀` of `S₀`, `P_S` of `S` and `P_T` of `T₀` such that the spectral system of `P_S` is an
arithmetic weak base change of that of `P₀` and the spectral system of `P_T` is a weak
induction of `ξ · ((ψ η^i) ∘ N)`.

Put `μ = (η^i)⁻¹` and `ν = (ψ η^i)⁻¹`. The class `c` is the class of the cuspidal determinant
twist `S₀.heckeDeterminantTwist μ`, presented by `P₀.heckeDeterminantTwist μ`. By
[`heckeDeterminantTwist_spectralSystem`](../../Automorphic/HeckeTwist/CuspidalSpectralTwist.md),
its spectral system is the system of `P₀` with each Satake parameter multiplied by the
canonical uniformizer value `μ(ϖ_v)`, restricted to a larger finite exceptional set.

## `S` is a weak base change of `c`

Since `η` is trivial on norms from `D` (`HasNormKernel.isTrivialOnNorm`), so is `(η^i)⁻¹`:
the lemma `HeckeCharacter.normComp_inv_pow_eq_one` of this file shows that the norm pullback
of `μ` to `D` is the trivial character.

The lemma `HeckeCharacter.eventually_finiteUniformizerValue_pow_inertiaDeg_eq_one` deduces
that for almost every place `v` of `E` and every place `w` of `D` above `v` with ramification
index one, `μ(ϖ_v)^{f(w|v)} = 1`. Outside a finite set where `μ` is ramified (supplied by
`exists_finset_isUnramifiedAt`,
[HeckeFiniteRamification](../Factors/HeckeFiniteRamification.md)), the published
`normComp_finiteUniformizerValue`
([WeakBaseChangeCentralCharacter](../../Automorphic/Unramified/WeakBaseChangeCentralCharacter.md))
identifies `μ(ϖ_v)^{f(w|v)}` with the uniformizer value at `w` of the norm pullback of `μ`,
which is trivial.

The lemma `SpectralSystem.IsArithmeticWeakBaseChangeOf.scale_of_eventually_pow_eq_one` of
this file then shows that weak base change survives scaling the downstairs system by such
multipliers: at a place where both the comparison and the power condition hold, the upstairs
parameters at `w` are the `f(w|v)`-th powers of the downstairs parameters at `v`, and
`Eigenvalues.power_scale` ([EigenvalueScaling](../../Representation/Unramified/EigenvalueScaling.md))
gives `(a · s)^f = a^f · s^f = s^f` when `a^f = 1`. Finally
`isArithmeticWeakBaseChangeOf_restrict_down_iff`
([WeakTransfer](../../Representation/Unramified/WeakTransfer.md)) passes from the scaled
system to its restriction, the spectral system of `P₀.heckeDeterminantTwist μ`.

## `c` is a weak automorphic induction of `ξ`

The published `heckeDeterminantTwistWeakInduction`
([HeckeDeterminantTwistWeakInductionProof](../../Automorphic/HeckeDeterminantTwistWeakInductionProof.md)),
applied to `P_T` and `ν`, shows that the spectral system of `P_T.heckeDeterminantTwist ν` is a
weak induction of `ξ · ((ψ η^i) ∘ N) · (ν ∘ N)`, and this character equals `ξ` pointwise.
Weak induction depends only on the Euler polynomials at almost every place
(`IsWeakInductionOf.of_sameEulerPolynomials`), so it remains to compare the Euler polynomials
of `P_T.heckeDeterminantTwist ν` and `P₀.heckeDeterminantTwist μ` at almost every place. The
chain of comparisons is:

- `P_T.heckeDeterminantTwist ν` has the Euler polynomials of the system of `P_T` scaled by
  `ν(ϖ_v)` (`sameEulerPolynomials_heckeDeterminantTwist`);
- the system of `P_T` has the Euler polynomials of the system of `P₀` scaled by `ψ(ϖ_v)`, since
  `T₀` is a determinant multiple of `S₀` by `ψ`
  (`sameEulerPolynomials_scale_of_isDeterminantMultiple`,
  [DeterminantMultipleSpectrum](../../Automorphic/DeterminantMultipleSpectrum.md)), and
  scaling both sides by `ν(ϖ_v)` preserves this (`sameEulerPolynomials_scale_iff`,
  [SpectralSystemScaling](../../Representation/Unramified/SpectralSystemScaling.md));
- scaling by `ψ(ϖ_v)` and then by `ν(ϖ_v)` is scaling by `μ(ϖ_v)` (`scale_scale`), because
  `ν ψ = (ψ η^i)⁻¹ ψ = (η^i)⁻¹ = μ` and canonical uniformizer values are multiplicative
  (`HeckeCharacter.inv_mul_mul_self_eq_inv`, `HeckeCharacter.finiteUniformizerValue_mul`);
- the system of `P₀` scaled by `μ(ϖ_v)` has the Euler polynomials of
  `P₀.heckeDeterminantTwist μ` (`sameEulerPolynomials_heckeDeterminantTwist`).

## Auxiliary lemmas of this file

- `SpectralSystem.IsArithmeticWeakBaseChangeOf.scale_of_eventually_pow_eq_one`: arithmetic
  weak base change is preserved by scaling the downstairs system by multipliers `a v` with
  `a v ^ f(w|v) = 1` for almost every `v` and every `w` above `v` of ramification index one.
- `HeckeCharacter.inv_apply`: `χ⁻¹ x = (χ x)⁻¹`.
- `HeckeCharacter.inv_mul_mul_self_eq_inv`: `(ψ φ)⁻¹ ψ = φ⁻¹`.
- `HeckeCharacter.finiteUniformizerValue_mul` in `Langlands.Automorphic.HeckeUniformizerValueProduct` shows that the canonical uniformizer value of a product is
  the product of the values.
- `HeckeCharacter.eventually_finiteUniformizerValue_pow_inertiaDeg_eq_one`: if the norm
  pullback of `μ` to `E` is trivial, then `μ(ϖ_v)^{f(w|v)} = 1` for almost every `v` and every
  `w` above `v` of ramification index one.
- `HeckeCharacter.normComp_inv_pow_eq_one`: if `η` is trivial on norms from `E`, the norm
  pullback of `(η^i)⁻¹` to `E` is trivial.
