# Discriminant bounds uniform in the regular cutoff

Write $p$ for the covering projection and $\Delta$ for `kpWeylDiscriminantFactor`, the square root of the absolute Weyl discriminant. For a test $f$, `kpDiscriminantTestMass` is

\[
 M(f)=\int |f(x)|\,\Delta(p(x))^{-1}\,d\mu(x).
\]

`kpDiscriminantTestMass_integrable` proves integrability on the locally split cover in characteristic zero with $n$ nonzero in the field. The projection is proper and the pushforward of Haar measure is Haar. Apply `generalLinearInverseDiscriminantLocalIntegrability` on the compact projection of the closed support of $f$. Pull back the resulting integrable function and multiply by the continuous compactly supported $|f|$.

`KPTraceBound` asks for a nonnegative $C$ and a locally integrable density $\Theta$ representing a distribution $\chi$ such that $\Delta(p(x))|\Theta(x)|\le C$ over the regular semisimple locus wherever $f(x)\ne0$. At a displayed finite place with the prescribed Steinberg defects, `KPCharacterOrZero.exists_traceBound` obtains such a constant for each irreducible admissible character or zero. It applies the compact bound from `KPCharacterBound` to the local estimates of `kpCharacterLocalIntegrability`.

Since $p(x)$ is regular semisimple almost everywhere, integration gives $|\chi(g)|\le M(f)C$ for every $|g|\le |f|$ (`KPTraceBound.norm_le`). This includes every regular cutoff of $f$ (`KPTraceBound.cutoff`).

For the isolated identity of `KPRegularFibre`, `kpFibre_hasSum_of_traceBound` assumes the identity on regular anti-genuine tests and bounds $C_{v,i}$ for the covered characters on the chosen test supports. If

\[
 \sum_{i\,\colon\,d(\mathrm{some}\ i)=t}|a(\mathrm{some}\ i)|\prod_{v\in V} C_{v,i}
\]

converges, the identity holds for the chosen anti-genuine tests. Multiply these summands by the fixed product of the test masses and apply `kpFibre_hasSum_of_dominated`. The existence of each individual constant does not establish convergence of this series.
