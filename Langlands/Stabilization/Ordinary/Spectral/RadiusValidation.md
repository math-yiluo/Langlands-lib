# From occupied radii to the two discrete identities

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–136, (3.2.3)–(3.2.4), uses the ordinary elliptic sum and its global weights. The comparison here concerns the connected case. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1 (1)–(2), p. 1241, give the distribution and spectral formulations. The equivalences for tests and pairs of labels are in X.5.9–11, pp. 1218–1219. The support argument below is derived from the semi-finiteness and determination method of X.5.3–4, pp. 1207–1213.

## Detecting a discrepancy

Work in one normalized irreducible spectrum `S`. For coefficients $a$, `radii S N a` is the image of the nonzero support of $a$ under $i\mapsto |\operatorname{Im}\nu_i|_N$. All these sizes are nonnegative by the defining norm formula. For semi-finite $d$ and a family satisfying `B.Inputs N`, `missed_radius` gives

$$
t\in\operatorname{radii}(d-B.\mathrm{coefficients})
\quad\Longleftrightarrow\quad
\neg\,\mathrm{Identity}(B,N,d,t).
$$

The matching-test formula `identity_iff` first replaces the right side's trace comparison by one on `S`. The transferred coefficients are semi-finite by `adelicDiscreteDecomposition`. Hence `project_eq` applies separately at this radius, using finite-rank interpolation on the bounded support of convolutions. Equality of projections conversely implies equality of traces by `trace_project`. A nonzero difference at any one constituent now witnesses failure at its radius.

`identity_iff_pairs` restricts the projection equality to each pair $(\nu,c^V)$ of that size at every admissible level. The reverse implication sums those pairs by `of_pairs`. `occupied_iff` tests the union of the two occupied sets, since any discrepant coefficient is nonzero on at least one side. `comparison` identifies the identities at all nonnegative radii with the full pair identity. None of these implications needs a separating family of archimedean multipliers.

## Ordinary comparison in a common realization

`OrdinaryCover.validate` assumes the quasisplit site, `D.Inputs`, `B.Inputs N`, preservation of imaginary size in transfer, the ordinary covers on that union and a cover at zero supplying exhaustiveness even for empty support. The displays use the untwisted dictionary with trivial character, matching tests, the recursive stable sources and their representatives. `OrdinaryCover.identity` compares the Arthur weights with the MW weights via their finite invariants. In particular the projection uses the target size, which agrees with the size used in the ordinary source sum under the stated preservation hypothesis.

If `M.Realizes K S N d`, the discrete operator trace at parameter zero realizes the pair trace in this basis. Applying `adelicSpectralIdentity` to the resulting coefficient equality gives both outside-unit and outside-spherical pair identities. Substitution in `adelicDiscreteDecomposition` gives $S.\mathrm{trace}(d)=B.\mathrm{distribution}$. This proves agreement under the displayed identifications. It does not construct the covers, prove the transfer inputs or independently establish the ordinary induction hypotheses. The direction used here starts with comparisons at individual radii and does not infer pair equality from an unseparated total distribution.
