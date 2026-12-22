# Vanishing of the sums of translated unipotent terms

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §9, pp. 128–129, the
identities (9.3) and (9.4) and the argument before them. Local Theorem 1′
is stated in *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §6.

## Arthur's argument

At this point of the induction, Local Theorem 1′ holds for functions in
\(\mathcal H(G_V,\zeta_V)\). Its part (a) gives
\(I^{\mathcal E}_M(\gamma,f)=I_M(\gamma,f)\) for \(\gamma\in\Gamma(M,V,\zeta)\).
The global induction hypothesis (1.4) gives
\(a^{M,\mathcal E}(\gamma)=a^M(\gamma)\) for proper Levi subgroups \(M\).
Together they give \(I^{\mathcal E}_{\rm par}(f)-I_{\rm par}(f)=0\). If \(G\)
is quasisplit, part (b) has two assertions. The first says that
\(S^G_M(M',\delta',f)\) vanishes unless \(M'=M^*\). The second says that
\(f\mapsto S^G_M(M^*,\delta,f)\) is stable. So \(S^G_{\rm par}(f)=0\) for
\(f\in\mathcal H^{\rm uns}(G_V,\zeta_V)\). The left-hand sides of (2.4) and
(2.5) of Proposition 2.2 therefore vanish.

Corollary 5.2 at the minimal Levi subgroup \(M_0\) gives (9.1),
\(I^{\mathcal E}_{\nu,\rm disc}(f)-I_{\nu,\rm disc}(f)=0\) for every
\(f\in\mathcal H(G_V,\zeta_V)\). If \(G\) is quasisplit it also gives (9.2),
\(S^G_{\nu,\rm disc}(f)=0\) for every unstable \(f\). The discrete terms of
Proposition 2.2 are the regrouped sums
\[
I^{\mathcal E}_{t,\rm disc}(f)-I_{t,\rm disc}(f)
=\sum_{\nu:\ \|{\rm Im}\,\nu\|=t}\bigl(I^{\mathcal E}_{\nu,\rm disc}(f)-I_{\nu,\rm disc}(f)\bigr),
\qquad
S^G_{t,\rm disc}(f)=\sum_{\nu:\ \|{\rm Im}\,\nu\|=t}S^G_{\nu,\rm disc}(f),
\]
so they vanish as well. What remains of (2.4) and (2.5) is
\[
\sum_z\bigl(I^{\mathcal E}_{z,\rm unip}(f,S)-I_{z,\rm unip}(f,S)\bigr)=0
\quad(f\in\mathcal H(G_V,\zeta_V)),
\tag{9.3}
\]
\[
\sum_z S^G_{z,\rm unip}(f,S)=0\quad(f\in\mathcal H^{\rm uns}(G_V,\zeta_V),\ G\text{ quasisplit}).
\tag{9.4}
\]

## The Lean statements

The statements are `Prop`-valued definitions. All inputs are hypotheses at
the test function \(f\). The parabolic terms are those of
`Langlands.Stabilization.Geometric.ParabolicForms`. The setting of (9.3) and
(9.4) is that of `Langlands.Stabilization.Geometric.ParabolicReduction`.

### `EndoscopicParabolicVanishingStatement`

For `Par : ParabolicTerms TV` and `f`, the conclusion is
`Par.endoscopicPar f = Par.invariantPar f`. The hypotheses, in order:

1. For every \(M\) and every basis element \(\gamma\), `coefficients.aEnd γ
   = coefficients.a γ` (\(a^{M,\mathcal E}(\gamma)=a^M(\gamma)\), from (1.4)).
2. `coefficients.a γ = 0` for \(\gamma\) outside `basis.Γorb`
   (\(\Gamma(M,V,\zeta)\)). Arthur defines \(a^M\) only on this set.
3. Local Theorem 1′(a): `endoscopicWeighted γ f = weighted γ f` for
   \(\gamma\) in `basis.Γorb`.

### `StableParabolicVanishingStatement`

For a distribution basis `DV` of \(G\) at \(V\), `Par`, a predicate
`Pr M e` on the endoscopic data of each \(M\), and `f`, the conclusion is
`Par.stablePar f = 0`. The predicate `Pr M e` stands for "\(M'=M^*\)". The
conclusion holds for every predicate, so the statement does not depend on
how \(M^*\) is singled out. The hypotheses, in order:

1. \(f\) is unstable: `f ∈ DV.stablyNull`.
2. The first assertion of Local Theorem 1′(b): if `¬ Pr M e`, the linear
   form `stableWeighted δ` is zero for every \(\delta\).
3. The second assertion: if `Pr M e`, the linear form `stableWeighted δ`
   vanishes on `DV.stablyNull`, which is what stability means for it.

Local Theorem 1′(b) assumes that \(G\) is quasisplit. The statement does not
need that assumption, because the hypotheses are explicit.

### `EndoscopicUnipotentVanishingStatement` (9.3)

The conclusion is
```
∑ᶠ z, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
  I.translateUnipotentForm C Q hT u z f) = 0
```
The hypotheses, in their Lean order:

1. – 14. The hypotheses of `EndoscopicParabolicReductionStatement`
   (Proposition 2.2(a)), in the same order.
15. – 17. The hypotheses of `EndoscopicParabolicVanishingStatement`, in the
    same order.
18. The regrouping `Idisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Inu ν f` for every
    `t`. Here `N` is a type of infinitesimal characters, `imNorm ν` stands
    for \(\|{\rm Im}\,\nu\|\), and `Inu ν` for \(I_{\nu,\rm disc}\).
19. The same regrouping for `IdiscE` and `InuE`
    (\(I^{\mathcal E}_{\nu,\rm disc}\)).
20. (9.1): `InuE ν f = Inu ν f` for every `ν`.

The regrouping is the identity that comes with the definitions of the
discrete parts. A family already indexed by \(t\) is the case `N = ℝ`,
`imNorm = id`.

### `StableUnipotentVanishingStatement` (9.4)

Here `h : G.toMultipleGroup.IsQuasiSplit`. The conclusion is
```
∑ᶠ z, I.translateStableUnipotentForm C Q hT CV h u z f = 0
```
The hypotheses, in their Lean order:

1. – 9. The hypotheses of `StableParabolicReductionStatement`
   (Proposition 2.2(b)), in the same order. The first is that \(f\) is
   unstable.
10. – 11. Hypotheses 2 and 3 of `StableParabolicVanishingStatement` for the
    predicate `Pr`.
12. The regrouping `Sdisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Snu ν f`.
13. (9.2): `Snu ν f = 0` for every `ν`.

### `UnipotentVanishingStatement`

The conjunction of the four statements.
