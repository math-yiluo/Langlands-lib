# Factorization of Kazhdan–Patterson intertwining integral continuations

`Langlands.KazhdanPatterson.kpNormalizedIntertwiningCoefficient` proves
`KPNormalizedIntertwiningCoefficientStatement` for the Kazhdan–Patterson cover of
`GL_r` over a number field. For each continuation `M` and each evaluation point
`g`, it gives a function `h` holomorphic on the strip
`n⟨λ + Re ν, β⟩ > −1` for every positive root `β`. The identity

\[
\left(\prod_{\alpha\in N(w)}\Lambda_\alpha(1+z_\alpha(\nu))\right)M(\nu,g)
=\left(\prod_{\alpha\in N(w)}\Lambda'_\alpha(1-z_\alpha(\nu))\right)h(\nu)
\]

holds on the continuation domain within the strip wherever all the displayed
completed L-function values are analytic. The cleared form also covers points
where a factor on the left vanishes.
[Statement](KPNormalizedIntertwiningCoefficientStatement.md)

The Lean proof applies `kpNormalizedIntertwiningCoefficientReduction` to
`kpNormalizedIntertwiningExistence` at the same universe level. The existence
theorem supplies a normalized intertwining family with a holomorphic evaluation
on the strip along flat sections and a cleared identity with the integral on
the dominant region. The reduction evaluates the family on the canonical flat
section and divides by the nonvanishing Iwasawa height character to obtain
`h`. It then clears local poles and uses the identity theorem to extend the
cleared equality to the specified domain of the continuation.
[Existence proof](KPNormalizedIntertwiningExistenceProof.md),
[reduction proof](KPNormalizedIntertwiningCoefficientReductionProof.md)
