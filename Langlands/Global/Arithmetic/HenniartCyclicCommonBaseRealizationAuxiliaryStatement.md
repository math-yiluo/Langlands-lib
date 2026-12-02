# Common CM bases with completion at the auxiliary place

`Langlands.Global.HenniartCyclicCommonBaseRealizationAuxiliaryStatement.{uK}`
strengthens the [even-degree common-base realization](HenniartCyclicCommonBaseRealizationEvenStatement.md).
The prime \(p\), local cyclic step \(S\) and local bounds \(B\) and \(T\)
are the same inputs. The fields \(F\) and \(E\), the lower even real degree,
the distinguished places \(v,w\), their completion square, and the upper
family retain their conditions. The statement also returns a single
`Taux : Extension S.base` in the common algebraic closure, Galois and
cyclic over `S.base.Carrier` of degree `S.degree`. An algebra equivalence
`S.top.Carrier ≃ₐ[S.base.Carrier] Taux.field` identifies it with the
specified cyclic step, using the lower algebra structure induced by
`S.embedding`.

The strengthened lower family
`Harris.HasCommonBaseConfigurationsWithAuxiliaryCompletion` supplies, for
each `B'` contained in `B`, the paired configuration over \(F\) with
inducing field \(D\). It also supplies the unique place `ws` of \(E\)
above the auxiliary place `Ps.v`, and an isomorphism
`κs : FiniteCompletion E ws.1 ≃+* Taux.field` continuous in both
directions. The completion map from \(F_{\mathrm{Ps.v}}\) to \(E_{\mathrm{ws}}\)
corresponds under `Ps.iso` and `κs` to the structure map from
`S.base.Carrier` to `Taux.field`. The configuration satisfies the alternative
`Nonempty (E →ₐ[F] D) ∨ ¬ Taux.field ≤ B'.field`, where inclusion on the
right is in the common algebraic closure of the lower local field.

The two projection lemmas forget these auxiliary data and recover
`Harris.HasCommonBaseConfigurations` and
`HenniartCyclicCommonBaseRealizationEvenStatement`.

## Mathematical origin

The statement records two consequences of the common CM model in the
Library's adaptation of Henniart (2000), §3.3, p. 449
(`henniart-2000-simple-proof`), for the paired places in Harris (1998), §4,
pp. 200–201 (`harris-1998-local-langlands`). The same central
automorphism of the rational Galois model defines the auxiliary embeddings
of \(F\) and \(E\), so their completions there realize the same local
extension as at the distinguished places. The model fields are preimages
of the embedded local fields. Inclusion of the cyclic local subfield in
the inducing field therefore gives an inclusion of model fields. The
even real degree uses the real quadratic subfield of Henniart (2001),
§5.1, p. 177 (`henniart-2001-langlands-locale-gln-jtnb`).
