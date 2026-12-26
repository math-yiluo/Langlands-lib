# Ordinary orbital integrals and ambient covolumes in regular stabilization

`GaloisTransfer.regularTamagawaReduction` proves
[RegularTamagawaReductionStatement](RegularTamagawaReduction.md): from
`RegularOrbitalDataStatement`, `GaloisTransfer.RegularCoefficientStatement` and
`GaloisTransfer.RegularStabilizationStatement` it derives
[RegularTamagawaStatement](RegularTamagawa.md). The two duality hypotheses, Ono's
evaluations and the ambient volume equalities of the conclusion are used as given. They
are passed to regular stabilization or used at the indicated steps, and nothing is
assumed about canonical measures.

## The ambient group

The private lemma `rationalComparison` applies `RegularOrbitalDataStatement` to the
inner identification `S.e` of the quasi-split form `S.J` with `G`, with the same orbital
data `m` on both sides. The adelic test function is continuous with compact support.
For each reference stable class $z$, the value at a rational representative $c$ is
$v_T\,O(f)$ at the localization of $c$. Ono's evaluation `m.Ono` at $z$ is
$v_T=\tau_1(T)$. The lemma `mul_finsum` moves the common factor $\tau_1(T)$ out of the
sum over rational classes, which gives `m.regularTerm f = S.torusTerm m f`. The rule
holds for every scalar, including zero. The same statement gives `m.normalized f z =
m.orbital f z` under `m.Ono`. Multiplying by the obstruction character and summing over
adelic classes gives `S.kappaOrbital m f p = S.ordinaryKappa m f p` for every regular
pair $p$.

## The endoscopic groups

The private lemma `stableComparison` applies `RegularOrbitalDataStatement` to the
identity inner identification of each endoscopic representative $H_i$. The group is
connected reductive by the quasi-split structure `quasiSplit` of the triple. The
endoscopic test and its measures are those of `t i`, and the test function is
continuous with compact support. Under `(t i).measures.Ono` the normalized integrals agree with the
ordinary ones, so `stableOrbital` equals `TripleSection.ordinaryStable` at every
strongly regular class of $H_i$.

## Matching and stabilization

Rewriting both sides of `TripleSection.Matches` with these two comparisons gives
`TripleSection.OrdinaryMatches`, so the two conditions are equivalent. Under ordinary
matching, `GaloisTransfer.RegularStabilizationStatement` applies with the two duality
hypotheses and the test function. Its third conclusion, combined with
`regularTerm = torusTerm`, is the identity for `torusTerm` with
`TripleSection.coefficient` and `TripleSection.stableTerm`.

## The ambient covolumes

The private lemma `valueComparison` applies `GaloisTransfer.RegularCoefficientStatement`
to the dual model `M`, to the coordinates `E.coeff i` and to the chosen torus coordinates
`AlgebraicFundamentalGroup.chosenChoice` of $H_i$. These are the coordinates in
`TripleSection.GroupVolumes`. The coefficient is
$\tau_1(G)\tau_1(H_i)^{-1}|\mathrm{Out}|^{-1}$ and the $H$ factor of the coordinates is
$\tau_1(H_i)$. Under `GroupVolumes` these are the covolumes of the measures on $G$ and
$H_i$. Hence the real cast of the coefficient is `volumeCoefficient`, and the complex
cast of the $H$ factor is the covolume on $H_i$.

In `stableTerm` the main proof replaces this factor by the covolume and each stable
orbital integral by its ordinary form, which gives `volumeStableTerm`. Substituting
both equalities termwise in the sum over the section gives the final identity under
ordinary matching.
