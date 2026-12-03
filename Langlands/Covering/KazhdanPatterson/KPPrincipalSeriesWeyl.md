# Weyl transport and scalar evaluation for genuine principal series

For a nonarchimedean local field \(F\), fix ranks \(r,n\), a central
cocycle \(\sigma\) on \(\mathrm{GL}_r(F)\) with coefficients in \(\mu_n(F)\),
a local splitting \(D\) for the projection, and a faithful coefficient
character \(\epsilon\). Write \(\widetilde T\) for the preimage of the
diagonal torus in the cover. `KPPrincipalSeriesCharacter` consists of a
maximal abelian subgroup \(\Omega\) of \(\widetilde T\) and a continuous
character \(\omega'\colon\Omega\to\mathbb C^\times\) whose restriction to
\(\mu_n(F)\) is \(\epsilon\). The topology on \(\Omega\) is inherited from
\(D\). The centre of \(\widetilde T\) lies in \(\Omega\), and
`centralCharacter` is restriction to that centre.

## Transport on the inducing character

Let \(w\) be a permutation and \(g\) any lift of its permutation matrix.
`weylTwist` takes the inverse image of \(\Omega\) under the torus automorphism
\(x\mapsto g^{-1}xg\). On that subgroup it gives the character
\(x\mapsto\omega'(g^{-1}xg)\). The automorphism carries the centralizer of
the inverse-image subgroup onto the centralizer of \(\Omega\), which is
\(\Omega\) by maximal commutativity. It fixes the coefficients by centrality.
Conjugation in the local group topology is continuous, so the resulting
character is continuous. The theorem `centralCharacter_weylTwist` compares
its restriction with `kpWeylTwist` on the centre.

## Evaluation in the two-stage induction

`torusRepresentation` uses `genuineTorusInduction` to induce \(\omega'\) to
\(\widetilde T\). With \(n\) nonzero in \(F\), `principalSeries` uses
`kpGenuinePrincipalSeries` to induce the torus representation along the
standard covered Borel, with the positive half modulus.

A vector \(f\) in the principal series can be evaluated at a cover element
\(x\), giving a smooth induction function on \(\widetilde T\). `scalarValue`
is \(f(x)(1)\). The outer action is right translation, so the scalar function
of \(g\cdot f\) is \(x\mapsto f(xg)(1)\). The scalar functions determine the
vectors by `scalarValue_injective`. In fact, for \(m\in\widetilde T\),
Borel covariance gives
\[
        f(mx)(1)=\delta^{1/2}(m)f(x)(m).
\]
The scalar is invertible. This identifies every value of the inner function
from evaluations at points of the total group.

## Kazhdan–Patterson instance

For a field with a primitive \(n\)-th root of unity, choose the Hilbert
pairing \(H\) in the source convention and the matching special-linear
pushout whose Steinberg symbol is \(H^{-1}\). Use `kpPullbackCocycle` with the
determinant correction and parameter \(c\), or the equivalent normalized
representative `steinbergKPCocycle`. Give it the topology from an open local
splitting as in Proposition 0.1.2 and p. 43. The definitions above also apply
to the other locally split central cocycles with the same coefficient group.

The source's \(\omega'\) and its torus-then-Borel induction occur in §I.1.
The conjugation for the Weyl-twisted inducing data is the one used in §I.2
for the target of the integral. The scalar evaluation and its injectivity
follow from those two induction steps and the positive half modulus.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §0.1, pp. 38–43 (PDF pp. 5–10), for the extension, parameter and
open splitting, §I.1, pp. 57–59 (PDF pp. 24–26), for the inducing data and
the two-stage induction, and §I.2, p. 62 (PDF p. 29), for the Weyl transport
of the inducing character and subgroup.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
