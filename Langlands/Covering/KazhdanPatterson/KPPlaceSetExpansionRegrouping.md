# Regrouping the Jacquet integrals by cosets

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetExpansionRegrouping` collects steps of
the passage from the sum of Jacquet integrals over the rational torus (the outcome of
`kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral` in
`KPStarSectionExchange`) to a finite sum over the cosets `KPPlaceSetTorusCosets D H S`.
Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, express the
Whittaker coefficient \(\Psi^*\) of the Eisenstein series on p. 120 as a sum over rational-torus
classes of products of local Jacquet integrals. The place-set cosets used in the regrouping here
also index their formula on p. 119, for a fixed finite set \(S\) of places, for the Whittaker
functional of the theta residue. This module supplies steps toward a finite place-set expansion of
\(\Psi^*\); the statements are internal steps of that route, and none is a literature statement
formalized verbatim.

## Notation

`D` is restricted product cocycle data for \(\mathrm{GL}_r(\mathbb A_K)\) over the tame linear
levels, with a natural number \(n > 0\) (`NeZero n`) and a commutative coefficient group \(A\);
`hA` is the hypothesis \(a^n = 1\) for every \(a \in A\), and a place is tame when it lies in
`kpNumberFieldTamePlaces n`. The local covers are topological groups, the lifted levels are open
at almost every place (`hOpen`), and each local projection is a local homeomorphism (`hπ`).
\(\sigma\) is a homomorphism from \(\mathrm{GL}_r(K)\) to the adelic cover lifting the rational
embedding (`hσ`), \(p\) = `kpNumberFieldAdelicProjection D`, and
\(U\) = `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` is the canonical unipotent lift family.

`H v` is a subgroup of the local cover at \(v\), `kpAdelicLocalProduct D H` is
\(\widetilde H_{*,\mathbb A}\), `kpAdelicTorusPreimage D` is \(\widetilde H_{\mathbb A}\), the
preimage of the diagonal torus, `kpPlaceSetCover D S` is \(\widetilde G_{\mathbb A}(S)\), and
`KPPlaceSetTorusCosets D H S` is the space of right cosets in
\(T = \widetilde H_{\mathbb A}(S) = \widetilde H_{\mathbb A} \cap \widetilde G_{\mathbb A}(S)\)
(`kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`) of the subgroup \(P \cap T\), where
\(P = \widetilde H_{*,\mathbb A}(S) = \widetilde H_{*,\mathbb A} \cap \widetilde G_{\mathbb A}(S)\)
(`kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S`), formed with `P.subgroupOf T`; the coset of
\(g \in T\) is \((P \cap T)\,g\). The local subgroups `H v` are arbitrary here, so \(P\) need not
lie in \(T\); when \(P \le T\) the coset is \(P g\) and the space is
\(\widetilde H_{*,\mathbb A}(S)\backslash \widetilde H_{\mathbb A}(S)\) (all from
`KPPlaceSetTorusCosets` and `KPAdelicTorusCosets`). `Quotient.out q` is the chosen representative
of a coset \(q\), an element of \(T\).

`kpJacquetIntegral U μ ψ F η` is \(\int F(\eta\, \sigma(P_{w_0})^{-1}\, \tilde n(Y))\,
\overline\psi(Y)\,dY\) (from `KPStarSectionExchange`), and
`kpPlaceSetWhittakerIntegral U μ ψ G F η` is the corresponding integral \(\Lambda_G(F, \eta)\)
restricted to the coordinates \(Y\) whose unipotent lift lies in \(G\) (from
`KPThetaWhittakerStatement`). \(f_\nu\) is `flatBorelFamily p f ν`, `borelTorusTwist hT ν`
is the character \(m \mapsto \prod_i \lVert t_i\rVert^{\nu_i}\) for \(p(m) = \mathrm{diag}(t)\), and
\(\delta_B^{1/2}\) is `borelHalfModulus p`. `IsBorelInducedLaw p U M hM χ f` is the left
transformation law: \(f(m\,e) = \chi(m)\,\delta_B^{1/2}(m)\,f(e)\) for \(m \in M\), and
\(f(u\,e) = f(e)\) for the lifts \(u\) by \(U\) of the adelic block unipotent matrices (from
`GenuineEisensteinSeries`).

## Definitions

- `kpPlaceSetCosetOf D H S g`: the coset \((P \cap T)\, g\) in `KPPlaceSetTorusCosets D H S`
  (with \(T\), \(P\) as in the notation above) when \(g \in T = \widetilde H_{\mathbb A}(S)\),
  and the coset of \(1\) otherwise.
- `kpStarTranslationFactor D hB hT ω' ν S g`, for \(\widetilde H_{*,\mathbb A}\) contained in the
  preimage of the Borel subgroup (`hB`) and of the diagonal torus (`hT`), and a character
  \(\omega'\) of \(\widetilde H_{*,\mathbb A}\): with \(h = g \cdot \mathrm{out}(q)^{-1}\) for
  \(q\) = `kpPlaceSetCosetOf D H S g`, it is
  \(\omega'(h)\,\lvert h\rvert^{\nu}\,\delta_B^{1/2}(h)\) when
  \(h \in \widetilde H_{*,\mathbb A}\), and \(0\) otherwise.

## Results

- `tsum_eq_finsum_tsum_ite_mul`: let \(Q\) be finite, \(J, \gamma\) complex families on a type
  \(\iota\), \(q : \iota \to Q\), and \(\Lambda : Q \to \mathbb C\). If \(J\) is summable and
  \(J_i = \gamma_i\,\Lambda(q_i)\) for every \(i\), then
  \[ \sum_i J_i = \sum_{q' \in Q} \Bigl(\sum_i [q_i = q']\,\gamma_i\Bigr)\,\Lambda(q'), \]
  where the inner sums are `tsum`s. No summability of \(\gamma\) is assumed.
- `summable_kpJacquetIntegral`: assume \(A\) is finite, \(\mu\) is a Haar measure of covolume one
  (`IsCovolumeOneAdeleHaar μ`), \(l\) satisfies `IsKPEisensteinDominant l`, \(\psi\) is a continuous
  character of \(\mathbb A_K\), \(F\) is continuous on the adelic cover, \((\eta_i)_{i \in \iota}\)
  is a family with \(\iota\) countable, and there is \(M \in [0, \infty)\) with
  \(\sum_i \lVert F(\eta_i x)\rVert \le M\,\mathrm{weight}_{l+\rho}(p(x))\) for all \(x\) (sums
  and bound in \([0,\infty]\)). Then \(i \mapsto\) `kpJacquetIntegral U μ ψ F (η i)` is summable.
- `mul_inv_out_kpPlaceSetCosetOf_mem`: for \(g \in \widetilde H_{\mathbb A}(S)\),
  \(g\cdot \mathrm{out}(\texttt{kpPlaceSetCosetOf}\ D\ H\ S\ g)^{-1} \in
  \widetilde H_{*,\mathbb A}(S)\).
- `kpPlaceSetWhittakerIntegral_flatBorelFamily_eq_mul_out`: assume `hB`, `hT` as above, \(\omega'\)
  a character of \(\widetilde H_{*,\mathbb A}\), and \(f\) satisfying
  `IsBorelInducedLaw p U (kpAdelicLocalProduct D H) hB ω' f`. Then for every character \(\psi\), set
  \(G\), \(\nu\) and \(g \in \widetilde H_{\mathbb A}(S)\),
  \[ \Lambda_G(f_\nu, g) = \texttt{kpStarTranslationFactor}\ D\ hB\ hT\ \omega'\ \nu\ S\ g \cdot
  \Lambda_G\bigl(f_\nu, \mathrm{out}(\texttt{kpPlaceSetCosetOf}\ D\ H\ S\ g)\bigr). \]
- `kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out`: assume
  - \(\mu\) is an additive Haar measure on the adeles for the Borel \(\sigma\)-algebra;
  - `hB`, `hT`, \(\omega'\) as above;
  - \(S\) is a finite set of places containing every archimedean place, and every place outside
    \(S\) is tame;
  - \(f(\mathrm{coverMap}(x)) = \prod^{\mathrm f}_v F_v(x_v)\) for every family \(x\), with
    \(F_v = 1\) on the lifted level and \(F_v = \Phi_v\) for every \(v \notin S\);
  - \(f\) satisfies `IsBorelInducedLaw p U (kpAdelicLocalProduct D H) hB ω' f`;
  - \(x\) is a family with \(x_v\) in the local torus preimage `kpLocalTorusPreimage D v` for every
    \(v\), and \(x_b\) is a family with \(\mathrm{coverMap}(x_b) = \sigma(P_{w_0})^{-1}\);
  - \(a'\) is a function of the coordinates with \(\kappa \ne 0\), where
    \(\kappa\) = `kpPlaceSetSplitIntegral μ S a' (1_G · kpAwayWhittakerFactor D hA Φ S ν ψ xb)` and
    \(G = \{Z : \mathrm{coverMap}(x_Z) \in \widetilde G_{\mathbb A}(S)\}\) (notation of
    `KPPlaceSetJacquetSwap`).

  Then, with \(\eta = \mathrm{coverMap}(x|_S)\) for \(x|_S\) = `D.restrictIn S x`, and
  \(\beta(x)\) = `kpPlaceSetSplitIntegral μ S a' (kpAwayWhittakerFactor D hA Φ S ν ψ (x * xb))`,
  \[ J(f_\nu, \mathrm{coverMap}(x)) = \frac{\beta(x)}{\kappa}\,
  \texttt{kpStarTranslationFactor}\ D\ hB\ hT\ \omega'\ \nu\ S\ \eta \cdot
  \Lambda_{\widetilde G_{\mathbb A}(S)}\bigl(f_\nu, \mathrm{out}(\texttt{kpPlaceSetCosetOf}\ D\ H\
  S\ \eta)\bigr), \]
  where \(J\) is `kpJacquetIntegral U μ ψ`.

## Proof

- `tsum_eq_finsum_tsum_ite_mul`: each \(J_i\) is the finite sum over \(q'\) of
  \([q_i = q']\,J_i\); each of these families is summable, being dominated in norm by \(J\), so
  the `tsum` and the finite sum exchange (`Summable.tsum_finsetSum`). On the fibre above \(q'\),
  \(J_i = \gamma_i\,\Lambda(q')\), and `tsum_mul_right`, which needs no summability, takes
  \(\Lambda(q')\) out of the `tsum`.
- `summable_kpJacquetIntegral`: the norm of the Jacquet integrand at \(\eta_i\) is
  \(\lVert F(\eta_i\,\sigma(P_{w_0})^{-1}\tilde n(Y))\rVert\), since \(\lvert\psi\rvert = 1\).
  Exchanging the sum over \(i\) with the lower integral (`lintegral_tsum`, the integrands being
  continuous) and using the bound, the sum of the lower integrals of the norms is at most \(M\)
  times the integral of \(\mathrm{weight}_{l+\rho}\) along \(\sigma(P_{w_0})^{-1}\tilde n(Y)\),
  which is finite by `integrable_iwasawaWeight_weylInversion`. Since the norm of each integral is at
  most the lower integral of the norm, the family is summable (`Summable.of_enorm`).
- `mul_inv_out_kpPlaceSetCosetOf_mem`: by definition the coset of \(g\) is
  \((P \cap T)\, g\), and `rightRel_subgroupOf_mul_inv_out_mem` gives the membership of
  \(g\,\mathrm{out}(q)^{-1}\) in \(P\).
- `kpPlaceSetWhittakerIntegral_flatBorelFamily_eq_mul_out`: write
  \(g = h \cdot \mathrm{out}(q)\) with \(h = g\,\mathrm{out}(q)^{-1} \in
  \widetilde H_{*,\mathbb A}\). The flat family \(f_\nu\) satisfies the induced law for
  \(\omega'\lvert\cdot\rvert^\nu\) (`isBorelInducedLaw_of_isFlatBorelFamily` with
  `isFlatBorelFamily_flatBorelFamily`), so `kpPlaceSetWhittakerIntegral_mul_left` takes out the
  factor \(\omega'(h)\lvert h\rvert^\nu\delta_B^{1/2}(h)\), which is the value of
  `kpStarTranslationFactor` at \(g\).
- `kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out`: \(\eta\) lies in
  \(\widetilde H_{\mathbb A}(S)\): its components are those of \(x\) on \(S\) (in the local torus
  preimages) and \(1\) outside \(S\) (`coverMap_mem_kpAdelicTorusPreimage_iff`,
  `mem_kpPlaceSetCover_iff`). The comparison identity
  `kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul` gives
  \(J \cdot \kappa = \Lambda(\eta)\cdot\beta(x)\); rewriting \(\Lambda(\eta)\) by the previous
  result and dividing by \(\kappa \ne 0\) gives the identity.
