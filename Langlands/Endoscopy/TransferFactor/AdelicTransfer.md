# Factorizable tests and orbital integrals for adelic transfer

Langlands and Shelstad, *On the definition of transfer factors* (1987),
§6.1, (6.1.1)–(6.1.4), take a product of local tests and form the transfer
by multiplying their local transfers. For a strongly \(G\)-regular rational
\(\gamma_H\) admitting an adelic image, the matching formula is
\[
 \Phi_{\mathbb A}^{\mathrm{st}}(\gamma_H,f^H)
  =\sum_{[\delta]} \Delta_{\mathbb A}(\gamma_H,\delta)
      \Phi_{\mathbb A}(\delta,f).
\]
The right side is (6.1.1). The left side sums the ordinary integrals over
the \(H(\mathbb A)\)-classes everywhere locally stably conjugate to
\(\gamma_H\). The right side ranges over the \(G(\mathbb A)\)-classes with
adelic image \(\gamma_H\). This module defines the tests and the ingredients
of the two sums.

## Product tests

`ProductTest` records the factors \(f_v\) with the unit test off a finite
set \(S\). Given \(S\) containing the infinite places, `adelicTransfer`
takes chosen target tests \(g_v\) for \(v\in S\) and sets
\[
 f^H=\bigotimes_v f^H_v,\qquad
 f^H_v=\begin{cases}g_v&v\in S,\\
 \mathbf 1_{K_{H,v}}&v\notin S.\end{cases}
\]
Local matching of the chosen factors is a separate condition. The local
spaces and units come from `Langlands.Endoscopy.Global.PlaceTests`.
In the ordinary single-group case `Coordinates` uses a single component
and trivial central character group. The test in LS §6.1 just before
(6.1.2) is \(\mathbf 1_{K_v}/\operatorname{vol}(K_v)\). The `GoodOutside`
hypotheses give volume one off \(S\), so this is precisely the unit used
here. The central equivariance in `IsUnitTest` introduces no extra support
when the central character group is trivial.

`ProductTest.tensor` realizes the restricted tensor with the infinite
places in one block. `Coordinates.toLocal` identifies the completion
points with the local test groups by group isomorphisms.
`ProductTest.value` evaluates \(f(x)=\prod_v f_v(x_v)\) on adelic points.
By `ProductTest.finite`, this is a finite product since \(x_v\in K_v\)
almost everywhere and the unit takes value one there.

## Class and measure hypotheses

`Classes` describes representatives in a specified adelic locus and
identifies each local conjugacy class by a unique label in a finite set.
`Classes.LocalGlobal` gives the converse local membership test and
determination of the global class by all its labels. `Classes.UnitSupport`
expresses the single contributing class condition used in §6.1 after
(6.1.3), where LS cite Lemma 8.3 of their reference [L2]. Away from
finitely many places only the label of one fixed adelic representative
can contribute. No nonvanishing or unit value of its integral is required.
These are explicit geometric and support hypotheses.

`Measures` supplies a two-sided Haar measure and compatible centralizer
and quotient measures. `Measures.phi` uses the ordinary specialization
of `Langlands.TraceFormula.TwistedOrbital` to give
\[
 \Phi_{\mathbb A}(\delta,f)
  =\int_{G_\delta(\mathbb A)\backslash G(\mathbb A)}
          f(x^{-1}\delta x)\,d\dot x ,
\]
where the denominator subgroup is the centralizer in the adelic group.
This is the unweighted integral of §6.1. The discriminant ratio belongs
to the full local transfer factor. LS specify unnormalized Tamagawa
measures. Here the measures are parameters, and `Classes.OrbitalProduct`
requires integrability and the individual orbit formula
\(\Phi_{\mathbb A}(\delta,f)=\prod_v\Phi_v(\delta_v,f_v)\)
for the chosen compatible measures. This condition uses `HasProd` for
the analytic product. It includes neither an interchange with class
summation nor the factor formula (6.1.2)–(6.1.3).
