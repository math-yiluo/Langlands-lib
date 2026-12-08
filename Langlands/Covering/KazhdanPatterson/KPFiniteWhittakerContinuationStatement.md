# Separating the complex Whittaker factors

Kazhdan and Patterson separate the archimedean Jacquet integrals from their Eisenstein Whittaker coefficient in §II.2 of *Metaplectic forms*, pp. 121–122. The section factorization uses the local splittings over the complex completions of a totally imaginary number field.

`kpFiniteAdelicCover` is the kernel of projection from the adelic extension to the infinite linear group. `IsKPComplexPlaceSplitting` identifies the complementary complex factors by continuous homomorphic sections of the local cover projections. The local embeddings at different complex places commute because they come from different coordinates of the restricted product of local covers. `kpAdelicComplexLift` multiplies these embeddings. `IsKPComplexSectionFactorization` expresses the section as the product of its finite component with a tuple of complex components on that decomposition.

`kpFiniteRootLFunction` uses the completed L-function in Tate's normalization. For the complex character of the root \((i,j)\) at \(v\), the angular weight is \(n(k_{v,i}-k_{v,j})\) and its norm exponent is \(n(s_{v,i}-s_{v,j})\). The formula removes the complex factors by multiplying by the entire reciprocals of the Tate L-factors, as in `HeckeCharacter.IsCompletedLFunction`. Kazhdan and Patterson's complex L-factor has an additional factor of \(\pi\) (p. 101).

## The finite coefficient

`KPFiniteWhittakerContinuationProperties` uses the global continuation data of Theorem II.2.3. Write \(\nu\in\mathbb C^r\) for the twist parameter and \(t_{ij}(\nu)=n(\nu_i-\nu_j)\). Let \(\chi_{ij}=\omega_{ij}^n\) be a root Hecke character and let \(\Lambda_{ij}(t)\) be the Tate-completed L-function of \(\chi_{ij}\|\cdot\|^t\). At each complex place take principal series parameters \((k_v,s_v)\) presenting the corresponding root powers of the inducing character. The additive character restricts there to \(z\mapsto e^{2\pi i(z+\bar z)}\). For any complex flat section \(F_v\), the local continuation \(J_v\) evaluates it at \(s_v+\nu\).

Fix a finite section \(G\) that admits a factorization in `kpEisensteinSections` for every choice of the complex components \(F_v(s_v)\). This condition gives the freedom to choose a nonzero normalized complex Jacquet value at a point of the closed chamber, as used in the proof of Corollary II.2.4. The same meromorphic function \(\Phi\) works for all those choices of \(F_v\) and adelic sections \(f\). With \(W\) the Whittaker coefficient at the identity, the defining equality on a common dense open set is

\[
\Phi(\nu)\prod_{v\mid\infty}
  \left[
    \frac{\prod_{i<j} L_{\mathbb C}(|\cdot|_{\mathbb C}\omega_{v,ij}(\nu)^n)}
         {\Gamma^n_{\mathbb C}(\omega_v(\nu))}
    J_v(s_v+\nu)\bigl(F_v(s_v+\nu)\bigr)
  \right]
=
\pi^{r_2 m}
\left(\prod_{i<j}\Lambda_{ij}(1+t_{ij}(\nu))\right) W(Eis_\nu f),
\]

where \(r_2\) is the number of complex places, \(m\) counts the positive roots, and \(L_{\mathbb C}\) has Kazhdan and Patterson's normalization. The factor \(\pi^{r_2m}\) converts the Tate-completed product on the right to theirs. The expression in brackets is `kpComplexNormalizedWhittakerFactor` times the local Jacquet continuation. The factorization on pp. 121–122 writes the unnormalized full coefficient as the finite coefficient times the complex Jacquet values. Substituting it into the displayed equality identifies \(\Phi\) with the continuation of \(\Gamma^n_\infty\Psi_f\) in the source.

The regular domain \(V\) of \(\Phi\) lies in the global continuation domain and the common analytic locus of both completed L-products. At a point in the closed positive chamber and off the loci \(\chi_{ij}\|\cdot\|^{t_{ij}(\nu)}=\|\cdot\|\), the statement gives a holomorphic extension of \(\Phi\) from \(V\) to a neighborhood of the point.

At an exceptional base character the limit on \(V\) is

\[
\lim_{\nu\to 0}
  \Phi(\nu)
  \left(\prod_{i<j} L_f(\chi_{ij}\|\cdot\|^{t_{ij}(\nu)})\right)^{-1}
  \prod_{v\mid\infty}\langle\lambda_1,F_v(s_v)\rangle
= a'\,W(\theta f).
\]

The complex Jacquet values here use the integrals at the base character. The simple root powers at an exceptional point are the idele norm, so the positive root powers have complex norm exponents \(j-i\) and angular weight zero. At these arguments the complex factors relating the finite limit to the completed limit of Theorem II.2.3 are positive, and the normalization of \(\theta\) by Tate-completed L-functions only rescales the positive constant. The quantified \(a'>0\) is common to the sections for the fixed inducing and continuation data. The source evaluates \(W(\theta f)\) by its expression for the exceptional Whittaker coefficient.

`KPFiniteWhittakerContinuationStatement` specializes this formulation to `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with its rational lift from `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and an injective coefficient character. The abstract local section at a complex place with trivial kernel character is given by `WeilHilbertSymbol.kpComplexPlaceSplitting`. The proposition takes local sections together with continuity for the given local topologies.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), pp. 101 and 121–122 (PDF pp. 68 and 88–89).
- J. Tate, *Number theoretic background*, Proceedings of Symposia in Pure Mathematics 33, Part 2 (1979), §3.2(3.2.1).
