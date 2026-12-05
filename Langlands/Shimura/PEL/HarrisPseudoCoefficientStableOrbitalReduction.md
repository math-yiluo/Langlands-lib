# Kottwitz's Lemma 3.1 for the Harris group from its regular case, the elliptic limit and the non-elliptic vanishing

`harrisPseudoCoefficientStableOrbitalReduction` proves
`HarrisPseudoCoefficientStableOrbitalReductionStatement`: for a finite-dimensional
coefficient `ρ`, the three propositions

- `HarrisRegularPseudoCoefficientStableOrbitalStatement` (the regular case),
- `HarrisStableOrbitalEllipticLimitStatement` (the passage from regular points
  to elliptic semisimple points), and
- `HarrisStableOrbitalNonEllipticVanishingStatement` (the vanishing at
  semisimple points that are not elliptic)

together imply `HarrisPseudoCoefficientStableOrbitalStatement` from
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, Kottwitz's Lemma 3.1 for the
Harris similitude group. The first proposition is the first step of Kottwitz's
proof of the lemma. The second is the part of his second step that Shelstad's
Lemma 2.9.3 covers. The third is the remaining part of that step, which
Shelstad's lemma does not cover. This file states the three propositions and
does not prove them.

The covariance condition `IsCentrallyCovariant` and the target statement are
defined in `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`. Test functions,
packet members, signed pseudo-coefficient traces, stable-class measures, the
signed stable orbital integral, the signs, the matrices `pointMatrices`,
semisimplicity and ellipticity are those of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`. The file adds the regular
semisimple locus, the vanishing at its non-elliptic points, and a pointwise form
of `HasStableOrbitalValues`.

## Definitions

`IsRegularSemisimple D C γ` says that for every real place \(\tau\) of \(E\)
the matrix `pointMatrices D C γ τ` of \(\gamma\) at \(\tau\) has \(n\) distinct
complex eigenvalues: its characteristic polynomial has a root multiset without
repetition. The real points of the Harris group are recorded by these matrices
and the multiplier, and over \(\mathbb C\) the group is a product of a
one-dimensional torus and one copy of \(\mathrm{GL}_n\) for each real place. A
semisimple element of \(\mathrm{GL}_n(\mathbb C)\) has a maximal torus as
centralizer exactly when its eigenvalues are distinct. So this is the usual
notion of a regular semisimple element, whose centralizer is a maximal torus.

`IsRegularSemisimple.isSemisimple` proves that such a point satisfies
`IsSemisimple D C γ`. At each place the characteristic polynomial splits over
\(\mathbb C\) and has distinct roots, so it is separable
(`Polynomial.nodup_roots_iff_of_splits`). It annihilates the matrix by
Cayley–Hamilton (`LinearMap.aeval_self_charpoly` with
`Matrix.charpoly_toLin'`), and an endomorphism annihilated by a squarefree
polynomial is semisimple (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`).

`HasRegularNonEllipticVanishing D C μ f` says that at every regular semisimple
point \(\gamma\) that is not elliptic, `stableOrbitalIntegral D C M f = 0` for
every choice `M : StableClassMeasures D C μ γ` of representatives and measures
on the stable class of \(\gamma\). It does not involve the coefficient. A regular
semisimple point is elliptic exactly when its centralizer, a maximal torus, is
compact modulo the centre. So this is the vanishing of the stable orbital
integrals at the regular points of every Cartan subgroup that is not compact
modulo the centre, Shelstad's hypothesis (2.9.1).

`HasStableOrbitalValuesAt D C ρ μ f γ` is the value part of
`HasStableOrbitalValues` at the single point \(\gamma\). For every choice
`M : StableClassMeasures D C μ γ`:

- if \(\gamma\) is not elliptic, `stableOrbitalIntegral D C M f = 0`;
- if \(\gamma\) is elliptic, the signed stable orbital integral equals
  \[
   e(I)\,\operatorname{Tr}\xi(\gamma)\,
     \operatorname{vol}(A^+\backslash I(\mathbb R))^{-1},
  \]
  written `compactFormSign D C γ` times the trace of
  `D.coefficientRepresentation ρ γ` divided by the total mass of the
  compact-form measure `M.compactForm`.

The integrability clause of `HasStableOrbitalValues` is not part of this
predicate.

`HasRegularStableOrbitalValues D C ρ μ f` asserts `HasStableOrbitalValuesAt` at
every regular semisimple point. `HasRegularStableOrbitalValues.nonEllipticVanishing`
proves that it implies `HasRegularNonEllipticVanishing D C μ f`, by taking the
first clause at each regular non-elliptic point.

## The three propositions

### The regular case

`HarrisRegularPseudoCoefficientStableOrbitalStatement` has exactly the hypotheses
of `HarrisPseudoCoefficientStableOrbitalStatement`: an irreducible coefficient,
a central character \(\chi\) of the coefficient, a Haar measure \(\mu\) on the
norm-one section, a packet member \(\pi_0\) and a test function \(f\) that is
`IsCentrallyCovariant` and has `HasSignedPseudoCoefficientTraces` for
\(\pi_0\). Its conclusion is `HasRegularStableOrbitalValues D C ρ μ f`, the
lemma at regular semisimple points only.
`harrisRegularPseudoCoefficientStableOrbital_of_full` proves that it follows
from `HarrisPseudoCoefficientStableOrbitalStatement`, because regular semisimple
points are semisimple (`IsRegularSemisimple.isSemisimple`). So this premise
asks for nothing beyond the lemma itself.

This is the first step of Kottwitz's proof (p. 659). There \(f_\infty\) is
replaced by a matrix coefficient of \(\pi^0_\infty\) and a result of
Harish-Chandra is applied. The regular orbital integral then vanishes off the
elliptic set. At an elliptic \(\gamma\) with centralizer \(T\) it equals
\((-1)^{\dim S_K}\Theta_{\pi^0}(\gamma^{-1})\) divided by the volume of
\(T(\mathbb R)\) modulo the identity component of the real points of the split
centre. Summing over representatives of the real Weyl group in the complex Weyl
group turns this into a sum of characters over the discrete series
\(L\)-packet. Harish-Chandra's character formula then gives
\(\operatorname{Tr}\xi(\gamma)\) divided by the volume.

### The elliptic limit

`HarrisStableOrbitalEllipticLimitStatement` is stated for every central
character \(\chi\), every Haar measure \(\mu\) on the norm-one section and every
test function \(f\) in `TestFunction σ χ`, without irreducibility, covariance or
trace hypotheses. If \(f\) satisfies `HasRegularStableOrbitalValues`, then at
every semisimple elliptic point \(\gamma_0\) and for every choice of
stable-class measures, the signed stable orbital integral of \(f\) equals the
elliptic value \(e(I)\operatorname{Tr}\xi(\gamma_0)\operatorname{vol}(A^+\backslash I(\mathbb R))^{-1}\).

Kottwitz's second step reads "The general case follows from Lemma 2.9.3 of
[S]". This proposition is the part of that step that Shelstad's lemma covers.

- Shelstad's hypothesis (2.9.1) (printed p. 2.18) is the vanishing of the
  stable orbital integrals on every Cartan subgroup that is not compact modulo
  the centre. The vanishing clause of `HasRegularStableOrbitalValues` gives it,
  as `HasRegularStableOrbitalValues.nonEllipticVanishing` records.
- Shelstad's Lemma 2.9.3 (printed p. 2.20) states that, under (2.9.1), for each
  Cartan subgroup \(T(\mathbb R)\) compact modulo the centre and
  \(\gamma_0\in T(\mathbb R)\),
  \[
   \lim_{\gamma\to\gamma_0}\Phi^{\mathrm{st}}_T(\gamma,f)
   =\operatorname{vol}\bigl(\bar T(\mathbb R)\backslash
     \bar G^0_{\gamma_0}(\mathbb R)\bigr)\,O^{\mathrm{st}}(\gamma_0,f).
  \]
  The bar denotes the inner form anisotropic modulo the centre, and the volume
  is taken for the transferred measures.
- Shelstad writes the proof only for \(G\) simply connected and semisimple,
  where such a Cartan subgroup is compact, and says that the general case
  involves only minor modification of the arguments but considerably more
  notation (printed p. 2.20). For the rest of her §2.9, \(G\) is simply
  connected and semisimple and \(T(\mathbb R)\) is compact. Her proof expresses
  each orbital integral at \(\gamma_0\) as a limit of derivatives of regular
  orbital integrals on that compact \(T(\mathbb R)\), for any Schwartz function
  (printed p. 2.21). For this she cites G. Warner, *Harmonic analysis on
  semi-simple Lie groups II* ([W2], §9.3.1, Theorem 8.5.1.6, §8.1.3) and
  Harish-Chandra's Lemma 37.4. The Harris group has a nontrivial centre and is
  not semisimple, so the proposition uses the lemma in the general form that
  Shelstad states but does not write out.
- An elliptic semisimple \(\gamma_0\) lies in a Cartan subgroup
  \(T(\mathbb R)\) compact modulo the centre. The elliptic clause at the
  regular points of \(T\) supplies the left side of Shelstad's formula, since
  \(\gamma\mapsto\operatorname{Tr}\xi(\gamma)\) is continuous. Dividing by the
  volume gives the elliptic formula at \(\gamma_0\), because centralizers of
  semisimple elements in the Harris group are connected.

### The non-elliptic vanishing

`HarrisStableOrbitalNonEllipticVanishingStatement` is stated for every central
character \(\chi\), every Haar measure \(\mu\) and every test function \(f\) in
`TestFunction σ χ`, and does not involve the coefficient. If \(f\) satisfies
`HasRegularNonEllipticVanishing`, then the signed stable orbital integral of
\(f\) vanishes at every semisimple point \(\gamma_0\) that is not elliptic, for
every choice of stable-class measures. Here \(\gamma_0\) is not elliptic when
some eigenvalue \(z\) of some matrix `pointMatrices D C γ₀ τ` has
\(|z|^2\) different from the multiplier of \(\gamma_0\).

This is a separate assertion. Kottwitz's sentence on the general case does not
treat it separately. Shelstad's Lemma 2.9.3 does not cover it: the lemma
concerns Cartan subgroups compact modulo the centre, and a non-elliptic
\(\gamma_0\) lies in no such subgroup. Neither source proves the proposition,
and the module cites no proof of it.

A possible route, not carried out in either source: let \(T\) be a Cartan
subgroup of the centralizer of \(\gamma_0\) that is fundamental in it. It
contains \(\gamma_0\), which is central in the centralizer. Since \(\gamma_0\)
is not elliptic, \(T\) is not compact modulo the centre of the Harris group, so
the stable orbital integrals vanish at the regular points of \(T\). A limit
formula of Harish-Chandra's type on this noncompact Cartan subgroup, summed over
the stable class of \(\gamma_0\), would then give the vanishing at \(\gamma_0\).
Shelstad's derivative formula on printed p. 2.21 is written for a compact
Cartan subgroup and does not supply this step.

### Signs

Shelstad's stable integral (printed p. 2.19) is
\(O^{\mathrm{st}}(\gamma_0,f)=\sum_\delta(-1)^{q(\delta)}O_\delta(f)\), with
\(q(\delta)=q(G^0_\delta)\). The Library's `stableOrbitalIntegral` uses
Kottwitz's signs `centralizerSign`,
\(e(G_\delta)=(-1)^{q(G^*_{\gamma_0})+q(G_\delta)}\), where \(G^*_{\gamma_0}\)
is the common quasi-split inner form of the centralizers in the stable class.
The two sums differ by the common factor \((-1)^{q(G^*_{\gamma_0})}\), and this
is `compactFormSign D C γ₀`, the sign \(e(I)\). Kottwitz's remark in the proof
on "the apparent discrepancy in signs" refers to this difference. The factor
does not affect the vanishing statements.

## Proof

`hasStableOrbitalValues_of_hasStableOrbitalValuesAt` turns the pointwise
predicate into `HasStableOrbitalValues` for a test function. For a semisimple
\(\gamma\) and stable-class measures `M`, the vanishing and elliptic clauses are
the two components of `HasStableOrbitalValuesAt`. The integrability clause is
`integrable_orbitalTest_of_isSemisimple` from
`Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits`, applied to each
representative `M.representatives i`, which is semisimple by `M.semisimple i`,
with its orbital measures `M.orbital i`. That theorem integrates every Harris
test function over every closed semisimple orbit.

`harrisPseudoCoefficientStableOrbitalReduction` takes the three propositions and
the hypotheses of the target. The regular-case proposition gives
`HasRegularStableOrbitalValues` for \(f\). At a semisimple \(\gamma\) with
stable-class measures `M`:

- if \(\gamma\) is not elliptic, the non-elliptic vanishing proposition, applied
  to the same \(\chi\), \(\mu\) and \(f\) with the hypothesis
  `HasRegularStableOrbitalValues.nonEllipticVanishing`, gives
  `stableOrbitalIntegral D C M f = 0`;
- if \(\gamma\) is elliptic, the elliptic limit proposition, applied to the same
  \(\chi\), \(\mu\) and \(f\), gives the elliptic value.

`hasStableOrbitalValues_of_hasStableOrbitalValuesAt` then concludes. The target
and the propositions fix the instance `Module.Finite ℚ A` by `D.finite_rat`, and
the proof fixes the same instance, so all four statements are compared at a
single instance.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Lemma 3.1 and its proof, with the
  regular case, the appeal to Shelstad's Lemma 2.9.3 and the remark on signs,
  are on printed p. 659 (PDF p. 7).
  [Original article](https://doi.org/10.1007/BF02100620)
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups`. Section 2.9, "A limit formula".
  Hypothesis (2.9.1) is on printed p. 2.18 (PDF p. 22). Lemma 2.9.2 and the
  definition of \(O^{\mathrm{st}}\) with the signs \((-1)^{q(\delta)}\) are on
  printed p. 2.19 (PDF p. 23). Lemma 2.9.3 is stated on printed p. 2.20
  (PDF p. 24), with the restriction of its proof to \(G\) simply connected and
  semisimple and \(T(\mathbb R)\) compact. The derivative formula for any
  Schwartz function, citing [W2] and Harish-Chandra's Lemma 37.4, is on printed
  p. 2.21 (PDF p. 25), and the end of the proof on printed p. 2.22 (PDF p. 26).
  The entry [W2] for Warner's book is on printed p. R.3 (PDF p. 88).
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)

At a regular semisimple point each eigenvalue has multiplicity one. The quasi-split exponent vanishes, so `compactFormSign_eq_one_of_isRegularSemisimple` gives compact-form sign one.
