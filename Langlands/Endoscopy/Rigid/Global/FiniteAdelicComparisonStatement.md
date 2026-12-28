# The finite adelic comparison

Fix a number field $F$, lifts $\iota$ of its places, and an admissible
finite index $i$. `FiniteAdelicComparisonStatement` asserts that every
$x\in H^2(F,P_i)$ satisfying `LevelH2.IsDistinguished` and every family
$W$ of canonical local extensions have equal images
$$
 x_{\mathbb A} = [p_i(\mathrm{Sh}(W))]
 \quad\text{in } H^2(\mathbb A,T_i\to U_i).
$$
On the left, `LevelH2.adelicImage` takes principal adeles and embeds in
the first torus of the resolution. On the right,
`LocalExtensions.adelicLevel` uses the chosen local representatives and
the decomposition sections to form the adelic Shapiro cocycle, then
projects it at $i$ and embeds in the resolution. Projection of
`LocalExtensions.adelic` along a tower gives this very representative,
so `LocalExtensions.adelic_atStage` holds by definition.

This is the finite-index comparison used in T. Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*
(2018), `kaletha-global-rigid-inner-forms-2018`, §3.5, proof of
Proposition 3.5.2 immediately before Lemma 3.5.3 (PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`).
Kaletha compares at each place by Corollary 3.3.8 and uses the
restricted product description from Kottwitz–Shelstad, Theorem C.1.B,
together with surjectivity of the isogeny on geometric local points.
The two finite images depend only on the indicated classes. The module
states the comparison without proving it. A change in the quotient of
[AdelicLevel](AdelicLevel.md) at each index need not supply a compatible
family of changes in the inverse-limit complex.
