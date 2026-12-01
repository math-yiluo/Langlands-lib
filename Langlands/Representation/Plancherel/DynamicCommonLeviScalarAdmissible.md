# `j_P` does not depend on `P ∈ P(M)`: admissible representations of finite length (target)

The module
`Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissible`
states one Prop-valued target,
`ConditionalDynamicCommonLeviScalarAdmissibleStatement`, and proves one
implication, `conditionalDynamicCommonLeviScalarAdmissible_of_general`.

The target is Waldspurger's IV.3 (1), "`j_P(π)` does not depend on
`P ∈ P(M)`", for the inducing representations of IV.1: admissible
representations of `M(F)` of finite length. It is the target
`ConditionalDynamicCommonLeviScalarStatement` of the module
`DynamicCommonLeviScalar`, with two more hypotheses on the inducing
representation `A`: `A.IsAdmissible` and `A.HasFiniteLength`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, DOI
10.1017/S1474748003000082, registered as `waldspurger-2003-plancherel`, PDF
SHA256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`
(PDF page = printed page − 234).

- IV.1, printed p.276 / PDF p.42: `P = MU`, `P' = MU'` are two
  semistandard parabolic subgroups with the same Levi and `(π, V)` is an
  admissible representation of `M`.
- Théorème IV.1.1, printed p.278 / PDF p.44: for `π` of finite length,
  `J_{P'|P}(π ⊗ χ)` is defined by convergent integrals on a cone and is
  rational.
- Start of IV.3, printed p.285 / PDF p.51: `π` is irreducible; where
  `I_P^G V'` is irreducible, `J_{P|P̄}(π') J_{P̄|P}(π')` is multiplication by
  `j_P(π')`, and `j_P` is a rational function on `O_ℂ`.
- IV.3 (1), printed pp.285–286 / PDF pp.51–52: "`j_P(π)` est indépendant de
  `P ∈ P(M)`."

## Provenance

The target is a derived statement. All its data except the two new
hypotheses, and its conclusion, are those of
`ConditionalDynamicCommonLeviScalarStatement`. `DynamicCommonLeviScalar.md`
explains how that target renders IV.3 (1). In short:

- `P = P_G(χ)`, `P' = P_G(ψ)`, with `Z_G(ψ) = Z_G(χ)` (hypothesis `hM`);
- one compact open subgroup `K` with the common-Levi splitting
  `CommonLeviSplitting.IsCommonLeviSplitting K χ ψ` and the four
  factorizations `G(F) = Q K` for `Q` among `P_G(χ)`, `P_G(χ⁻¹)`, `P_G(ψ)`,
  `P_G(ψ⁻¹)`;
- `j_P` is the canonical scalar `conditionalCanonicalRationalScalar` of `χ`
  for `A`, formed from the conditional data `p`, `q`, `DForward`,
  `DReverse`, `D`, `hi`, and `j_{P'}` that of `ψ` for
  `Aψ = changeRepresentation χ ψ hM A`, formed from `p'`, `q'`,
  `DForward'`, `DReverse'`, `D'`, `hi'`;
- the conclusion compares the two scalars through
  `rationalUnramifiedFunctionFieldEquiv` along `parameterChangeIso χ ψ hM`.

The new hypotheses are `_hA : A.IsAdmissible` and
`_hfl : A.HasFiniteLength`. Waldspurger states IV.3 (1) for an irreducible
`π`; an irreducible admissible representation is admissible of finite
length, so the target covers the case of the source. The hypotheses are
those of Théorème IV.1.1 (admissible as in IV.1, of finite length), which
gives the rational continuation of the operators `J_{P'|P}` that the proof
of IV.3 (1) composes. For two parabolics with a common Levi this theorem is
`conditionalDynamicCommonLeviContinuation` (module
`DynamicCommonLeviContinuationProof`), which assumes `A` admissible and of
finite length. The general target has neither hypothesis.

## The target

`ConditionalDynamicCommonLeviScalarAdmissibleStatement` has the binders of
`ConditionalDynamicCommonLeviScalarStatement` in the same order, with
`(_hA : A.IsAdmissible) (_hfl : A.HasFiniteLength)` inserted right after
`A`. Its conclusion is

```
conditionalCanonicalRationalScalar ψ … K hK hPK' hOppK' Aψ p' q' … hi'
  = rationalUnramifiedFunctionFieldEquiv … (parameterChangeIso χ ψ hM)
      (conditionalCanonicalRationalScalar χ … K hK hPK hOppK A p q … hi).
```

## The implication from the general target

`conditionalDynamicCommonLeviScalarAdmissible_of_general` assumes
`ConditionalDynamicCommonLeviScalarStatement` and proves
`ConditionalDynamicCommonLeviScalarAdmissibleStatement`: it applies the
general target to the same data and drops the two hypotheses on `A`.

## Not proved here

The target. This module does not prove the general target
`ConditionalDynamicCommonLeviScalarStatement` either.

## Axioms

The implication uses no axioms beyond those of its dependencies (the
standard `propext`, `Classical.choice` and `Quot.sound`). The target is a
`def … : Prop` and introduces no axioms.
