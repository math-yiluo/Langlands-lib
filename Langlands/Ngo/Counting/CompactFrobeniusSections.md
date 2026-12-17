# Condensed and adic sections at a geometric point

Let \(x:\operatorname{Spec}\Omega\to X\) be a point with \(\Omega\)
separably closed, and let \(\sigma\) be an endomorphism of
\(\operatorname{Spec}\Omega\) with \(x\circ\sigma=x\). For a prime \(\ell\)
and an adic sheaf \(A\) on \(X\), let \(M\) be its image under
`adicSheafEquivCondensedMod` and let \(N=x^*M\) in the condensed model.

`FrobeniusComparison.condensed_sections_comparison` assumes that
\(g:N\to N\) sends every section \(v:\mathbf 1\to N\) to its pullback
along \(\sigma\), using \(x\circ\sigma=x\) to identify the target.
Then there is a \(\overline{\mathbb Q}_\ell\)-linear equivalence
\[
  b:\operatorname{Hom}(\mathbf 1,N)
      \;\simeq\; \Gamma(\operatorname{Spec}\Omega,x^*A)
  \qquad\text{with}\qquad
  b(g\circ v)=\operatorname{Gal}(\sigma)b(v).
\]
The source is `pointSections` followed by `WeilCoefficients.toModuleCat`.
The target uses adic pullback, with the operator `galoisGlobalSections`.
This formulation allows the point of an algebraic closure of a finite
field and its geometric Frobenius.

## Proof

The common parameter for the two spaces is an adic morphism
\(w:\mathbf 1_{\mathrm{adic}}\to x^*A\). On the condensed side,
`condensedSectionOfAdicSection` transports \(w\) through the equivalence
of models and its isomorphisms for the unit and pullback. On the adic
side `stalkElement` evaluates \(w\) at the unit section. Both assignments
are additive bijections by the results in
`LambdaAdicWeilSheafStalkFrobenius` and `LambdaAdicWeilSheafStalkModels`.

Postcomposing \(w\) with multiplication by \(c\) gives scalar multiplication
on its adic section. Naturality moves the multiplication to the source
of \(w\), where `condensedSectionOfAdicSection_smul_comp` identifies its
condensed action with precomposition by `scalarEndRingHom`. The equality
`scalarEndRingHom_eq_pointUnitEndRingHom` makes this exactly the scalar
action on `pointSections` after restriction of scalars.

Finally `adicUpperStarSectionMap` pulls back the parameter \(w\) along
\(\sigma\). The hypothesis on \(g\) and
`condensedSectionOfAdicSection_adicUpperStarSectionMap` identify its
action on the condensed section. The corresponding statement for the
adic section is `galoisGlobalSections_globalSectionOfModHom`. The lemma
`of_section_bijections` composes the inverse condensed bijection with the
adic one and uses these scalar and operator identities to prove linearity
and the intertwining equation.

This is the section comparison underlying the trace calculation in
`WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace`,
expressed directly for the two operators. It requires no basis or
finite-dimensionality assumption.
