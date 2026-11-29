# Integration by parts on the norm-one rational quotient

Both results of this module concern an affine group scheme \(G\), locally of finite type over a number field \(F\), which is assumed to be connected reductive (`IsConnectedReductive G`). They are stated on the norm-one rational quotient \(G(F)\backslash G(\mathbb A)^1\) with its quotient Haar measure `normOneRationalQuotientHaarMeasure`. Connected reductivity is used twice: it makes this quotient measure finite, and it makes the Haar measure of \(G(\mathbb A)^1\) invariant under right translations (unimodularity), from which the quotient measure is invariant under right translation by every element of \(G(\mathbb A)^1\). Delorme assumes \(G\) connected reductive throughout (§2, journal p. 5).

`normOnePairingIntegrationByParts` proves `NormOnePairingIntegrationByPartsStatement`. Let \(c\colon\mathbb R\to G(\mathbb A)^1\) be a continuous map and let \(R_t\) be right translation of the quotient by \(c(t)\). Let \(f,g,df,dg\) be arbitrary complex functions on the quotient such that, for every point \(q\) and every real \(t\), the function \(s\mapsto f(R_sq)\) has derivative \(df(R_tq)\) at \(t\) and \(s\mapsto g(R_sq)\) has derivative \(dg(R_tq)\) at \(t\). Assume that the three products \(f\bar g\), \(df\,\bar g\) and \(f\,\overline{dg}\) are integrable on the quotient. Then

\[
\int df\,\bar g=-\int f\,\overline{dg}.
\]

No further regularity of \(c\), \(f\) or \(g\) is assumed, and the map \(c\) need not be a one-parameter subgroup.

Proof. Under connected reductivity each \(R_t\) preserves the quotient measure, which is finite. The Leibniz rule expresses the derivative of \(s\mapsto f(R_sq)\overline{g(R_sq)}\) at \(t\) as the value at \(R_tq\) of \(D=df\,\bar g+f\,\overline{dg}\), and \(D\) is integrable. The shear \((t,q)\mapsto(t,R_tq)\) on the product of the interval \((0,1]\) with the quotient preserves the product measure. Integrability of \(D\) on the quotient therefore gives integrability of \((t,q)\mapsto D(R_tq)\) on that product, and Fubini gives integrability along almost every orbit. On such an orbit the fundamental theorem of calculus identifies the time integral with the difference of the products at \(R_1q\) and \(R_0q\). The quotient integrals of these two endpoint products agree by invariance of the measure under \(R_1\) and \(R_0\) and integrability of \(f\bar g\). A second use of Fubini gives \(\int D=0\), which is the asserted identity.

`normOnePairingIntegrationByParts_word` iterates the identity, under the same connected reductivity hypothesis. Let \(c_i\) be continuous maps \(\mathbb R\to G(\mathbb A)^1\) indexed by a type \(I\), and let \(f_u,g_v\) be functions on the quotient indexed by words in \(I\). Assume that \(f_u\bar g_v\) is integrable for all words \(u,v\), and that for every letter \(i\) the function \(f_{iu}\) is the derivative of \(f_u\) along the right translations by \(c_i\) in the sense above, and likewise \(g_{iv}\) of \(g_v\). Then for all words \(u,v\), with \(u\) of length \(r\) and reversal \(u^{\mathrm{rev}}\),

\[
\int f_u\,\bar g_v=(-1)^r\int f_{\varnothing}\,\overline{g_{u^{\mathrm{rev}}v}}.
\]

The proof is an induction on \(u\), applying the first identity to the pair \(f_u\), \(g_v\) with derivatives \(f_{iu}\), \(g_{iv}\).

## Source

The identity is the integration step for transposing a right-orbit derivative in the sesquilinear pairing on \(G(F)\backslash G(\mathbb A)^1\), the "taking adjoint" step in the proof of (4.6) in Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, §4.2, journal pp. 17–18, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107). Delorme uses it for an Eisenstein series and a square-integrable form; the statement here is for arbitrary functions with the stated derivatives and integrable products, and derives the identity from invariance of the measure and Fubini.
