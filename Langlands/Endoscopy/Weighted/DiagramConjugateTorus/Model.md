# Reductivity of the closed model of the conjugate torus

This module proves that the integral model of the torus \(S\) in
[`DiagramConjugateTorusStatement`](../DiagramConjugateTorus.md) is reductive.
The declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`.

## Extending homomorphisms through closed models

Let \(R\) be a domain with fraction field \(K\).

- `homOfEq` transports a morphism of integral models over a generic
  homomorphism \(f\) along an equality \(f=f'\).
- `exists_hom_of_isClosedImmersion'`: let \(c:C\to N\) be a morphism of
  integral models over \(j:H\to G\) whose underlying morphism of schemes is a
  closed immersion, and \(\varphi:M\to N\) a morphism over \(t\gg j\) for some
  \(t:T\to H\). Then there is a morphism \(M\to C\) over \(t\). This is
  `CentralizerModelReduction.exists_hom_of_isClosedImmersion` (in
  [`CentralizerModelReductionProof`](../CentralizerModelReductionProof.md),
  stated there for local-field models) over an arbitrary domain, with the same
  proof. The generic fibre of \(M\) is schematically dense in \(M\), because
  \(\operatorname{Spec}K\to\operatorname{Spec}R\) is schematically dominant
  (`isSchemeTheoreticallyDominant_specAlgebraMap`). On it, \(\varphi\) factors
  through \(c\). `exists_over_factor_of_schematic_precomp` extends the
  factorization to a morphism \(a\) with \(a\gg c=\varphi\). The morphism \(a\)
  respects the group laws because \(c\) is a monomorphism
  (`IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono`). Its
  generic fibre is \(t\), since the base change of \(c\) is a monomorphism.

## Reductivity

Let \(F\) be a nonarchimedean local field, \(L\) the inertia fixed field and
\(\mathcal O\) its ring of integers `fixedFieldIntegers F`. The module declares
local instances for the algebra \(\mathcal O_F\to\mathcal O\) and its scalar
tower over \(L\), taken from `Valuation.HasExtension`.

`isReductive_of_conj` takes an integral model \(M\) of \(G\) over
\(\mathcal O_F\), closed morphisms of models \(e_P:P\to M\) over \(s:S\to G\) and
\(e_Q:Q\to M\) over \(t:T\to G\) with \(Q\) reductive, an integral section \(w\)
of \(M'=\)`M.baseChangeUnramified` with generic point \(y\), and an isomorphism
\(c_L:B_L S\cong B_L T\) such that \(c_L\) followed by \(B_L(t)\) and the inner
automorphism of \(y^{-1}\) is \(B_L(s)\). It concludes that \(P\) is reductive.

1. Let \(P'\), \(Q'\) be the base changes of \(P\), \(Q\) to \(\mathcal O\)
   (`baseChangeUnramified`). `Hom.baseChangeCoefficients` gives morphisms
   \(e_P':P'\to M'\) and \(e_Q':Q'\to M'\). They are closed by
   `isClosedImmersion_baseChangeCoefficients`.
2. Composing with the integral inner automorphisms `M'.innerHom` of \(w^{-1}\)
   and \(w\) gives closed morphisms \(a:Q'\to M'\) over \(B_L(t)\) followed by
   the inner automorphism of \(y^{-1}\), and \(b:P'\to M'\) over \(B_L(s)\)
   followed by that of \(y\) (`IsClosedSubgroup.comp_iso`).
3. The hypothesis on \(c_L\) says that \(e_P'\) lies over \(c_L\) followed by
   the generic map of \(a\). Rearranged, \(e_Q'\) lies over \(c_L^{-1}\)
   followed by the generic map of \(b\). `exists_hom_of_isClosedImmersion'`
   gives morphisms \(P'\to Q'\) over \(c_L\) and \(Q'\to P'\) over
   \(c_L^{-1}\). `IntegralModel.Iso.ofHoms` makes them an isomorphism
   \(P'\cong Q'\).
4. \(Q'\) is reductive by `IsReductive.baseChange`, hence so is \(P'\)
   (`IsReductive.of_iso`). `valuationInteger_fpqc` shows that
   \(\mathcal O_F\to\mathcal O\) is faithfully flat and quasi-compact on
   spectra, and `IsReductive.of_baseChange` descends reductivity to \(P\).

`isReductive_of_conj` runs under `maxHeartbeats 1000000`.
