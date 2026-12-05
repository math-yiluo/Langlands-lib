# Shelstad's limit formula at elliptic semisimple points of the Harris group

`HarrisShelstadEllipticLimitStatement` is Shelstad's Lemma 2.9.3 for the Harris
similitude group. It is written in the vocabulary of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`: test functions `TestFunction σ χ`,
stable-class measures `StableClassMeasures`, the signed stable orbital integral
`stableOrbitalIntegral`, the matrices `pointMatrices`, `IsSemisimple`, `IsElliptic`
and Kottwitz's sign `compactFormSign`. `IsRegularSemisimple` and
`HasRegularNonEllipticVanishing` are from
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`. This file
states the proposition and does not prove it.

## Statement

Fix a central character \(\chi\), a Haar measure \(\mu\) on the norm-one section and
a test function \(f\) in `TestFunction σ χ`. Assume
`HasRegularNonEllipticVanishing D C μ f`: the stable orbital integrals of \(f\)
vanish at every regular semisimple point that is not elliptic. Let \(\gamma_0\) be
an elliptic semisimple point, with elliptic proof `e₀` and stable-class measures
`M₀`. Let \(\gamma_k\) be regular semisimple elliptic points, with elliptic proofs
`hell k` and stable-class measures `M k`, all with the multiplier of
\(\gamma_0\), and with \(\gamma_k \to \gamma_0\). Write
\(\operatorname{vol}_k\) for the total mass of `(M k).compactForm (hell k)` and
\(\operatorname{vol}_0\) for that of `M₀.compactForm e₀`. These are finite Haar
masses of compact groups that model the anisotropic inner forms of the
centralizers modulo the positive real scalars. Then
\[
  \operatorname{vol}_k \cdot \mathrm{SO}(\gamma_k, f)
  \longrightarrow
  e(\gamma_0)\,\operatorname{vol}_0 \cdot \mathrm{SO}(\gamma_0, f),
\]
where \(\mathrm{SO}\) is `stableOrbitalIntegral` for the given packages and
\(e(\gamma_0)\) is `compactFormSign D C γ₀`.

## Relation to Shelstad's Lemma 2.9.3

Shelstad's lemma (printed p. 2.20) assumes her hypothesis (2.9.1), the vanishing of
the stable orbital integrals on the Cartan subgroups that are not compact modulo the
centre. Then, for each Cartan subgroup \(T(\mathbb R)\) compact modulo the centre
and each \(\gamma_0 \in T(\mathbb R)\),
\[
  \lim_{\gamma\to\gamma_0}\Phi^{\mathrm{st}}_T(\gamma, f; dt, dg)
  = \operatorname{vol}\bigl(\bar T(\mathbb R)\backslash\bar G^0_{\gamma_0}(\mathbb R)\bigr)\,
    O^{\mathrm{st}}(\gamma_0, f; dh, dg),
\]
with \(\gamma\) regular in \(T(\mathbb R)\). The bar denotes the inner form that is
anisotropic modulo the centre, and the volume is computed for the measures
transferred from \(dt\) and \(dh\). The proposition differs from this formula in
four ways, all of them changes of normalization.

**Volumes.** Let \(A = A_G(\mathbb R)^0\) be the identity component of the real
points of the split centre, the positive real scalars `positiveRealScalars`. All of
Shelstad's groups contain \(A\): \(G(\mathbb R)\), \(T(\mathbb R)\),
\(G^0_{\gamma_0}(\mathbb R)\) and the inner forms \(\bar T(\mathbb R)\) and
\(\bar G^0_{\gamma_0}(\mathbb R)\). These have infinite Haar mass. Fix a Haar
measure \(da\) on \(A\) and disintegrate every Haar measure along it:
\(dt = da\,d\dot t\) and \(dh = da\,d\dot h\), and likewise for the transferred
measures on the inner forms. The groups \(A\backslash\bar T(\mathbb R)\) and
\(A\backslash\bar G^0_{\gamma_0}(\mathbb R)\) are compact, because the inner forms
are anisotropic modulo the centre. Shelstad's quotient volume is the ratio of two
finite masses:
\[
  \operatorname{vol}\bigl(\bar T(\mathbb R)\backslash\bar G^0_{\gamma_0}(\mathbb R)\bigr)
  = \frac{\operatorname{vol}\bigl(A\backslash\bar G^0_{\gamma_0}(\mathbb R)\bigr)}
    {\operatorname{vol}\bigl(A\backslash\bar T(\mathbb R)\bigr)} .
\]
Multiply both sides of her formula by the finite mass
\(\operatorname{vol}(A\backslash\bar T(\mathbb R))\). The left side becomes
\(\operatorname{vol}(A\backslash\bar T(\mathbb R))\,\Phi^{\mathrm{st}}_T(\gamma, f; dt, dg)\),
which does not depend on \(dt\). The right side becomes
\(\operatorname{vol}(A\backslash\bar G^0_{\gamma_0}(\mathbb R))\,O^{\mathrm{st}}(\gamma_0, f; dh, dg)\),
which does not depend on \(dh\).

These finite quantities are the ones in the proposition. The isomorphism
`splitCentreContinuousEquiv` (`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`)
writes \(G(\mathbb R)\) as \(A \times G_1\), with \(G_1\) the norm-one section
`normOne σ`, where the multiplier has absolute value \(1\). Since \(A\) is central,
the centralizer of a point \(\delta\) is \(A\) times the centralizer
`sliceCentralizer D δ` of its normalization `normalized σ δ` in \(G_1\). Take
\(dg = da \times \mu\), and on the centralizer \(da\) times the centralizer measure
`(M.orbital i).centralizer`. Then the factor \(A\) cancels in the quotient
\(G_\delta(\mathbb R)\backslash G(\mathbb R)\). Shelstad's orbital integral at
\(\delta\) becomes the integral over `orbitalQuotient D δ` with the compatible
quotient measure `(M.orbital i).quotient`, which `stableOrbitalIntegral` uses. The
group `compactCentralizer` is the Library's model of the anisotropic inner form of
the centralizer modulo \(A\). Its measure `M.compactForm e` and the centralizer
measures `(M.orbital i).centralizer` have Haar density `M.densityScale` with respect
to the same trace form \(B(X, Y) = \sum_\tau \operatorname{Re}\operatorname{tr}(X_\tau Y_\tau)\)
(`HasTraceDensity`). This is the transfer of measures to the inner form. So
\(\operatorname{vol}_k = \operatorname{vol}(A\backslash\bar T_k(\mathbb R))\) for
the torus \(T_k\) centralizing \(\gamma_k\). Hence
\(\operatorname{vol}_k \cdot \mathrm{SO}(\gamma_k, f)\) is the left side after the
multiplication, and its value does not depend on the package `M k`. Likewise
\(\operatorname{vol}_0 = \operatorname{vol}(A\backslash\bar G_{\gamma_0}(\mathbb R))\).
In the Harris group centralizers of semisimple elements are connected, so
\(G^0_{\gamma_0} = G_{\gamma_0}\).

**Signs.** Shelstad's
\(O^{\mathrm{st}}(\gamma_0, f) = \sum_\delta (-1)^{q(\delta)} O_\delta(f)\)
(printed p. 2.19) differs from `stableOrbitalIntegral`, which carries Kottwitz's
signs `centralizerSign`, by the factor \(e(\gamma_0)\) =
`compactFormSign D C γ₀`. This is explained in the section "Signs" of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`. Since
\(e(\gamma_0)^2 = 1\), Shelstad's right side becomes
\(e(\gamma_0)\operatorname{vol}_0\,\mathrm{SO}(\gamma_0, f)\). At a regular point,
elliptic or not, every centralizer in the stable class is a maximal torus. These tori
are isomorphic over \(\mathbb R\), and each is its own quasi-split inner form. So
Kottwitz's signs \(e(G_\delta) = (-1)^{q(G^*_\gamma) + q(G_\delta)}\) are all \(1\)
there. This holds also at regular non-elliptic points, whose tori are not compact
modulo the centre. Hence at every regular point the Library's stable orbital
integral is Shelstad's \(\Phi^{\mathrm{st}}_T\) (Definition 2.4.2, printed p. 2.5).
That is an unsigned sum of the orbital integrals over the conjugacy classes in the
stable class. In particular `HasRegularNonEllipticVanishing` is Shelstad's
hypothesis (2.9.1). At regular elliptic points, such as the \(\gamma_k\), the tori
are compact modulo the centre.

**Sequences.** Shelstad's limit is taken inside one Cartan subgroup \(T(\mathbb R)\).
The proposition instead allows any sequence of regular elliptic points with the
multiplier of \(\gamma_0\) that tends to \(\gamma_0\). The two forms agree:

- An elliptic semisimple \(\gamma_0\) lies in a Cartan subgroup \(T(\mathbb R)\)
  compact modulo the centre. All such Cartan subgroups are conjugate under
  \(G(\mathbb R)\), so each \(\gamma_k\) is conjugate to some \(t_k\) regular in
  \(T(\mathbb R)\). Both sides of the formula are invariant under conjugation.
- The elements of \(T(\mathbb R)\) with a given multiplier form a compact set. So
  every subsequence of \((t_k)\) has a further subsequence converging to some
  \(t \in T(\mathbb R)\). Characteristic polynomials depend continuously on the
  point, so \(t\) has the characteristic polynomials of \(\gamma_0\). Hence
  \(t = w(\gamma_0)\) for some \(w\) in the complex Weyl group
  \(\Omega(G, T)\).
- \(\Phi^{\mathrm{st}}_T\) is invariant under \(\Omega(G, T)\), since \(\gamma\)
  and \(w(\gamma)\) are stably conjugate. So along the subsequence the values at
  \(t_k\) equal those at \(w^{-1}(t_k) \to \gamma_0\), and Shelstad's formula
  gives the limit. Every subsequence has a further subsequence with the same limit,
  so the whole sequence converges to it.

**Test functions.** Shelstad's lemma is stated for functions \(f\) in
Harish-Chandra's Schwartz space \(\mathcal C(G(\mathbb R))\) of the full group.
Section 2.3 defines orbital integrals first for \(f \in C_c^\infty(G(\mathbb R))\)
(printed p. 2.3) and then for \(f \in \mathcal C(G(\mathbb R))\) (printed p. 2.4).
Definition 2.4.2 (printed p. 2.5) defines \(\Phi^{\mathrm{st}}_T\) for
\(f \in \mathcal C(G(\mathbb R))\). Directly after (2.9.1) (printed p. 2.18) she
notes that some applications require \(f\) to be \(C_c^\infty\), and that this does
not concern her. A Library test function in `TestFunction σ χ` is smooth, compactly
supported on the norm-one section, and transforms under \(A\) by \(\chi\). Unless it
is zero, it does not decay along \(A\). So it is neither compactly supported on
\(G(\mathbb R)\) nor a Schwartz function there. A cutoff produces a function in the
subspace \(C_c^\infty(G(\mathbb R)) \subset \mathcal C(G(\mathbb R))\), to which
the lemma applies. Choose a smooth compactly supported
function \(\varphi\) on \(A\) that is \(1\) near the scale
\(\sqrt{|\nu(\gamma_0)|}\) of \(\gamma_0\) (`scale σ γ₀`), and put
\(\tilde f(g) = \varphi(\mathrm{scale}(g))\,f(g)\). Under the factorization
\(G(\mathbb R) = A \times G_1\), the support of \(\tilde f\) lies in the product of
the support of \(\varphi\) and the support of \(f\) on \(G_1\). So \(\tilde f\) is
smooth and compactly supported on \(G(\mathbb R)\), and in particular lies in
\(\mathcal C(G(\mathbb R))\). Conjugation preserves the
multiplier, hence the scale. The orbital integral of \(\tilde f\) at \(\delta\) is
therefore \(\varphi(\mathrm{scale}(\delta))\) times the orbital integral of \(f\)
at \(\delta\) over the norm-one section at the multiplier level of \(\delta\)
(`orbitalTest`). The factor is constant on stable classes. So the vanishing
hypothesis `HasRegularNonEllipticVanishing` for \(f\) gives Shelstad's (2.9.1) for
\(\tilde f\). The points \(\gamma_k\) and \(\gamma_0\) all have the multiplier of
\(\gamma_0\), so there \(\varphi(\mathrm{scale}) = 1\), and the stable orbital
integrals of \(\tilde f\) and \(f\) agree. This is why the proposition fixes the
multiplier along the sequence.

## Scope of Shelstad's proof

Shelstad proves the lemma only for \(G\) simply connected and semisimple, where a
Cartan subgroup compact modulo the centre is compact. She says that the general case
"involves only minor modification of the arguments, but considerably more notation"
(printed p. 2.20). Her proof expresses each orbital integral at \(\gamma_0\) as a
limit of derivatives of regular orbital integrals on \(T(\mathbb R)\) (printed
p. 2.21), using Harish-Chandra's results as presented by Warner, and ends on printed
p. 2.22. The Harris group has a nontrivial centre and is not semisimple. The
proposition is the general form of the lemma, which Shelstad states but does not
write out.

## Use

`harrisShelstadEllipticLimitReduction` in
`Langlands.Shimura.PEL.HarrisShelstadEllipticLimitReduction` derives
`HarrisStableOrbitalEllipticLimitStatement`, the elliptic limit step of Kottwitz's
Lemma 3.1, from this proposition.

## Sources

- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups`. Section 2.3 defines orbital
  integrals for \(f \in C_c^\infty(G(\mathbb R))\) on printed p. 2.3 (PDF p. 7)
  and for \(f\) in the Schwartz space \(\mathcal C(G(\mathbb R))\) on printed
  p. 2.4 (PDF p. 8). Definition 2.4.2, the stable orbital integral
  \(\Phi^{\mathrm{st}}_T\) for \(f \in \mathcal C(G(\mathbb R))\), is on printed
  p. 2.5 (PDF p. 9). Section 2.9, "A limit formula": hypothesis (2.9.1) and the
  remark on \(C_c^\infty\) functions directly after it, on printed p. 2.18 (PDF p. 22), Lemma 2.9.2 and the definition
  of \(O^{\mathrm{st}}\) on printed p. 2.19 (PDF p. 23), Lemma 2.9.3 with the
  restriction of its proof on printed p. 2.20 (PDF p. 24), the proof on printed
  pp. 2.21–2.22 (PDF pp. 25–26).
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Lemma 3.1 and its proof, printed
  p. 659 (PDF p. 7), where the general case is derived from Shelstad's Lemma 2.9.3.
  [Original article](https://doi.org/10.1007/BF02100620)
