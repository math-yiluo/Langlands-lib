# Reduction of the parabolic terms to discrete and unipotent terms

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, Proposition 2.2 and its
proof, pp. 19–22. The expansions and coefficients are those of *A stable
trace formula I. General expansions* (`arthur-stable-trace-formula-I`).

## Arthur's proposition

Let \(I_{\rm par}\), \(I^{\mathcal E}_{\rm par}\) and \(S^G_{\rm par}\) be
the parabolic terms of p. 18 (module
`Langlands.Stabilization.Geometric.ParabolicForms`). Proposition 2.2 states:

(a) In general,
\[
I^{\mathcal E}_{\rm par}(f)-I_{\rm par}(f)
=\sum_t\bigl(I^{\mathcal E}_{t,\rm disc}(f)-I_{t,\rm disc}(f)\bigr)
-\sum_z\bigl(I^{\mathcal E}_{z,\rm unip}(f,S)-I_{z,\rm unip}(f,S)\bigr).
\tag{2.4}
\]

(b) If \(G\) is quasisplit and \(f\) is unstable,
\[
S^G_{\rm par}(f)=\sum_t S^G_{t,\rm disc}(f)-\sum_z S^G_{z,\rm unip}(f,S).
\tag{2.5}
\]

The sums over \(t\) converge absolutely. Arthur proves (a) as follows.

1. By the geometric expansions (STF I, Proposition 2.2 and Theorem 10.1(a)),
   \(I^{\mathcal E}_{\rm par}(f)-I_{\rm par}(f)=(I^{\mathcal E}(f)-I(f))
   -(I^{\mathcal E}_{\rm orb}(f)-I_{\rm orb}(f))\).
2. The orbital terms are
   \(\sum_{\gamma}(a^{G,\mathcal E}(\gamma)-a^G(\gamma))f_G(\gamma)\)
   (STF I, (2.11) and Lemma 7.2(a)).
3. The global induction hypothesis (1.4), applied to STF I (2.8) and
   (10.10), gives \(a^{G,\mathcal E}(\gamma)-a^G(\gamma)=
   a^{G,\mathcal E}_{\rm ell}(\gamma,S)-a^G_{\rm ell}(\gamma,S)\).
4. Hence the orbital difference is
   \(I^{\mathcal E}_{\rm ell}(f,S)-I_{\rm ell}(f,S)\) by STF I (8.5) and
   (8.8), and Lemma 2.1(a) turns it into the sum over \(z\).
5. The spectral expansions and the analysis of their terms (STF I,
   Propositions 3.1, 3.3, 10.5 and Theorem 10.6, with (1.4) and the local
   induction hypothesis) give
   \(I^{\mathcal E}(f)-I(f)=\sum_t(I^{\mathcal E}_{t,\rm disc}(f)
   -I_{t,\rm disc}(f))\), with the global multiplier estimate (3.3) of
   STF I.

Part (b) is the same argument. It uses STF I Theorem 10.1(b), Lemma 7.2(b),
Proposition 10.3(b) and (8.9), Lemma 2.1(b) and STF I Proposition 10.5 and
Theorem 10.6. Since \(f\) is unstable, \(f^{\mathcal E}_G\) vanishes on
\(\Delta(G,V,\zeta)\). Proposition 10.3(b) says
\(b^G(\delta)=b^G_{\rm ell}(\delta,S)\) off \(\Delta(G,V,\zeta)\).

## The Lean statements

The statements are `Prop`-valued definitions. They use the setting of the
statement of Lemma 2.1 (module
`Langlands.Stabilization.Geometric.EllipticUnipotentReduction`). That is a
number field \(F\), a global \(K\)-group \(G\) with central data
\((Z,\zeta)\), finite sets of places \(V\) and \(S\) with distribution
bases `DV`, `DS`, an unramified product `P` with single-index convention
`I`, coefficient families `C` at \(S\) and `CV` at \(V\), the centre `Q` of
\(G\) with a test space stable under central translates (`hT`), a central
Jordan decomposition `J` and an unramified test `u`. In addition they take:

- `Par : ParabolicTerms TV`, the data of the parabolic terms;
- functions `IT`, `ITE` (part (a)) or `SG` (part (b)) on the test space,
  standing for \(I(f)\), \(I^{\mathcal E}(f)\) and \(S^G(f)\);
- families `Idisc`, `IdiscE` or `Sdisc : ℝ → TV.space → ℂ`, standing for
  \(I_{t,\rm disc}\), \(I^{\mathcal E}_{t,\rm disc}\) and
  \(S^G_{t,\rm disc}\). The parameter \(t\) is real. Arthur's \(t\) is a
  nonnegative real number, and a family that vanishes for negative \(t\)
  gives the same sums.

The orbital parts are written with the summands of
`Langlands.Stabilization.Geometric.GeometricForms`:
`CV.invariantTerm orbital f γ` \(=a^G(\gamma)f_G(\gamma)\),
`CV.endoscopicTerm orbital f γ` \(=a^{G,\mathcal E}(\gamma)f_G(\gamma)\) and
`CV.residualTerm orbital f δ` \(=b^G(\delta)f^{\mathcal E}_G(\delta)\),
summed over the whole basis. The Library statement
`GeometricExpansionStatement` expresses the forms `invariantForm`,
`endoscopicForm` and `residualForm` of that module as these sums when the
supports are covered.

All inputs are hypotheses at the given test function \(f\): the geometric
and spectral expansions of STF I, the global multiplier estimate, the
coefficient identities from (1.4), the inputs of Lemma 2.1 and the spectral
reduction to the discrete parts.

### `EndoscopicParabolicReductionStatement` (part (a))

The conclusion is
```
Summable (fun t => ‖IdiscE t f - Idisc t f‖) ∧
  Par.endoscopicPar f - Par.invariantPar f =
    (∑' t, (IdiscE t f - Idisc t f)) -
      ∑ᶠ z, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
        I.translateUnipotentForm C Q hT u z f)
```
The hypotheses, in their Lean order:

1. The geometric expansion of \(I(f)\):
   `IT f = Par.invariantPar f + ∑ᶠ γ, CV.invariantTerm orbital f γ`
   (STF I, Proposition 2.2, with \(I_{\rm orb}(f)\) written out as in
   (2.11)).
2. The geometric expansion of \(I^{\mathcal E}(f)\):
   `ITE f = Par.endoscopicPar f + ∑ᶠ γ, CV.endoscopicTerm orbital f γ`
   (STF I, Theorem 10.1(a) and Lemma 7.2(a)).
3. The sum \(I_{\rm orb}(f)\) has finitely many nonzero terms.
4. The sum \(I^{\mathcal E}_{\rm orb}(f)\) has finitely many nonzero terms.
5. The coefficient identity of step 3 above: for every basis element
   \(\gamma\), `CV.aEnd γ - CV.a γ` equals
   \(a^{G,\mathcal E}_{\rm ell}(\gamma,S)-a^G_{\rm ell}(\gamma,S)\). Here
   \(a^{G,\mathcal E}_{\rm ell}(\cdot,S)\) (`I.aEndEllS C u`) is taken as zero
   off `CV.ΓEell` and \(a^G_{\rm ell}(\cdot,S)\) (`I.aEllS C u`) as zero off
   `DV.Γell`. These are the ranges of the sums (8.8) and (8.5).
6. – 12. The seven hypotheses of `EndoscopicEllipticReductionStatement`
   (Lemma 2.1(a)), in the same order: stability of `CV.ΓEell` under central
   translation of unipotent elements, STF II Proposition 2.1(a) at \(V\),
   the central case of STF II Corollary 2.2(a) at \(V\), and the finiteness
   of the sums defining \(I^{\mathcal E}_{\rm ell}(f,S)\),
   \(I_{\rm ell}(f,S)\), \(I^{\mathcal E}_{\rm unip}(f_z,S)\) and
   \(I_{\rm unip}(f_z,S)\).
13. The spectral reduction:
    `HasSum (fun t => IdiscE t f - Idisc t f) (ITE f - IT f)`.
14. Absolute convergence:
    `Summable (fun t => ‖IdiscE t f - Idisc t f‖)`. This is the global
    multiplier estimate (3.3) of STF I in the form used.

The first conjunct of the conclusion repeats hypothesis 14, which is
Arthur's assertion that the sum over \(t\) converges absolutely. The second
conjunct is (2.4). Here `∑'` is the unconditional sum over \(t\in\mathbb R\)
given by hypothesis 13, and the sum over \(z\) is the `finsum` over
`Q.BoundedQuotient Z V` (\(Z(G)^-_{V,o}\)), as in Lemma 2.1.

### `StableParabolicReductionStatement` (part (b))

Here `h : G.toMultipleGroup.IsQuasiSplit`. The conclusion is
```
Summable (fun t => ‖Sdisc t f‖) ∧
  Par.stablePar f = (∑' t, Sdisc t f) -
    ∑ᶠ z, I.translateStableUnipotentForm C Q hT CV h u z f
```
The hypotheses, in their Lean order:

1. \(f\) is unstable: `f ∈ DV.stablyNull`.
2. The geometric expansion of \(S^G(f)\):
   `SG f = Par.stablePar f + ∑ᶠ δ, CV.residualTerm orbital f δ`
   (STF I, Theorem 10.1(b) and Lemma 7.2(b)).
3. STF I Proposition 10.3(b) with (8.9): for \(\delta\) outside the stable
   subset `DV.Δ`, `CV.b h δ` \(=b^G(\delta)\) equals
   \(b^G_{\rm ell}(\delta,S)\) (`I.bEllS C h u δ`), taken as zero off
   `CV.ΔEell`, the range of the sum (8.9).
4. – 7. The hypotheses of `StableEllipticReductionStatement` (Lemma 2.1(b))
   other than the instability of \(f\), in the same order.
8. The spectral reduction: `HasSum (fun t => Sdisc t f) (SG f)`.
9. Absolute convergence: `Summable (fun t => ‖Sdisc t f‖)`.

The finiteness of the sum \(S^G_{\rm orb}(f)\) is not needed. On `DV.Δ` the
terms vanish because \(f\) is unstable. Off `DV.Δ` they agree with the
terms of \(S^G_{\rm ell}(f,S)\).

### `ParabolicReductionStatement`

The conjunction of the two statements, with the same universe parameters.
