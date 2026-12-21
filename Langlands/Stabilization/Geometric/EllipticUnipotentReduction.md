# Reduction of the elliptic forms to central translates of unipotent forms

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, Lemma 2.1 and its proof,
pp. 16–18. The forms and coefficients are those of *A stable trace formula I.
General expansions* (`arthur-stable-trace-formula-I`), §8, and the inputs are
Proposition 2.1 and Corollary 2.2 of *A stable trace formula II. Global
descent* (`arthur-stable-trace-formula-II`).

## Arthur's lemma

Let \(Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\) (STF III, p. 16) and, for \(z\) in
this group, let \(f_z(x)=f(zx)\). Arthur's translated unipotent forms are
\(I_{z,\rm unip}(f,S)=I_{\rm unip}(f_z,S)\),
\(I^{\mathcal E}_{z,\rm unip}(f,S)=I^{\mathcal E}_{\rm unip}(f_z,S)\) and
\(S^G_{z,\rm unip}(f,S)=S^G_{\rm unip}(f_z,S)\). Lemma 2.1 states:

(a) \(I^{\mathcal E}_{\rm ell}(f,S)-I_{\rm ell}(f,S)=\sum_{z\in Z(G)^-_{V,o}}
\bigl(I^{\mathcal E}_{z,\rm unip}(f,S)-I_{z,\rm unip}(f,S)\bigr)\);

(b) if \(G\) is quasisplit and \(f\) is unstable,
\(S^G_{\rm ell}(f,S)=\sum_{z\in Z(G)^-_{V,o}}S^G_{z,\rm unip}(f,S)\).

Arthur's proof expands the left-hand sides by (8.5), (8.8) and (8.9) of
STF I. A basis element \(\gamma\) whose semisimple part is not central
contributes nothing, by Proposition 2.1 of STF II. An element with central
semisimple part has a Jordan decomposition \(\gamma=z\alpha\) with \(\alpha\)
unipotent, and the central case of the descent formula, Corollary 2.2 of
STF II, turns its coefficient into a unipotent coefficient of \(\alpha\).

## The Lean statements

The three statements are `Prop`-valued definitions. They range over a number
field \(F\), a global \(K\)-group \(G\) with central torus \(Z\) and character
\(\zeta\), finite sets of places \(V\) and \(S\) with distribution bases `DV`
at \(V\) and `DS` at \(S\), an unramified product `P` of `DV` and `DS` with
single-index convention `I`, coefficient families `C` at \(S\) and `CV` at
\(V\), the centre `Q` of \(G\), a test space stable under central translates
(`hT`), and a central Jordan decomposition `J : DV.CentralJordan Q hT` from
`Langlands.Stabilization.Geometric.CentralJordan`. The sums over
\(Z(G)^-_{V,o}\) are `finsum`s over `Q.BoundedQuotient Z V`, and \(f_z\) is
`Q.classTranslate TV hT z f` (both from
`Langlands.Stabilization.Geometric.CentralTranslates`).

The statements take the inputs from STF II as hypotheses, in the form they
have at \(V\): after the expansions (8.4), (8.6) and (8.7) of STF I over the
unramified indices \(k\) or \(\ell\), which give the coefficients
`Indexed.aEllS`, `Indexed.aEndEllS`, `Indexed.aUnipS`, `Indexed.aEndUnipS`,
`Indexed.bEllS` and `Indexed.bUnipS`. They also assume that the sums involved
have finitely many nonzero terms, which Arthur's sums have.

### `EndoscopicEllipticReductionStatement` (part (a))

The conclusion is
```
I.endoscopicEllipticForm C CV u f - I.ellipticForm C u f =
  ∑ᶠ z, (I.translateEndoscopicUnipotentForm C Q hT CV u z f -
    I.translateUnipotentForm C Q hT u z f)
```
The hypotheses, in their Lean order:

1. For \(z\) in \(Z(G)^-_{V,o}\) and unipotent \(\alpha\) (in `DV.Γunip`),
   \(z\alpha\) lies in the extended elliptic set `CV.ΓEell`
   (\(\Gamma^{\mathcal E}_{\rm ell}(G,V,\zeta)\)) exactly when \(\alpha\)
   does. Arthur uses the forward direction when he writes an element of
   \(\Gamma^{\mathcal E}_{\rm ell}(G,V,\zeta)\) with central semisimple part as
   \(z\alpha\) with \(\alpha\in\Gamma^{\mathcal E}_{\rm unip}(G,V,\zeta)\).
   The converse makes the pairs \((z,\alpha)\) run over exactly these
   elements.
2. Proposition 2.1(a) of STF II at \(V\): for \(\gamma\) in
   `CV.ΓEell` that is not a central translate (`¬ J.IsCentral γ`),
   \(a^{G,\mathcal E}_{\rm ell}(\gamma,S)=a^G_{\rm ell}(\gamma,S)\). Here
   \(a^G_{\rm ell}(\gamma,S)\) is taken as zero off
   \(\Gamma_{\rm ell}(G,V,\zeta)\) (`DV.Γell.indicator`).
3. The central case of Corollary 2.2(a) of STF II at \(V\): for \(z\) and
   \(\alpha\) in `CV.ΓEunip`,
   \(a^{G,\mathcal E}_{\rm ell}(z\alpha,S)-a^G_{\rm ell}(z\alpha,S)=
   a^{G,\mathcal E}_{\rm unip}(\alpha,S)-a^G_{\rm unip}(\alpha,S)\), with
   \(a^G_{\rm ell}\) and \(a^G_{\rm unip}\) taken as zero off
   \(\Gamma_{\rm ell}(G,V,\zeta)\).
4. The sum defining \(I^{\mathcal E}_{\rm ell}(f,S)\) has finitely many
   nonzero terms.
5. The sum defining \(I_{\rm ell}(f,S)\) has finitely many nonzero terms.
6. For each \(z\), the sum defining \(I^{\mathcal E}_{\rm unip}(f_z,S)\) has
   finitely many nonzero terms.
7. For each \(z\), the sum defining \(I_{\rm unip}(f_z,S)\) has finitely
   many nonzero terms.

### `StableEllipticReductionStatement` (part (b))

Here `h : G.toMultipleGroup.IsQuasiSplit`. The conclusion is
```
I.stableEllipticForm C CV h u f =
  ∑ᶠ z, I.translateStableUnipotentForm C Q hT CV h u z f
```
The hypotheses, in their Lean order:

1. \(f\) is unstable: `f ∈ DV.stablyNull`.
2. For \(z\) and \(\beta\) in the unipotent part `DV.ΔEunip`, \(z\beta\)
   lies in `CV.ΔEell` (\(\Delta^{\mathcal E}_{\rm ell}(G,V,\zeta)\)) exactly
   when \(\beta\) does. This is the analogue of hypothesis 1 of part (a).
3. Proposition 2.1(b) of STF II at \(V\): for \(\delta\) in `CV.ΔEell`,
   outside the stable subset `DV.Δ` and not a central translate
   (`¬ J.IsCentralE δ`), \(b^G_{\rm ell}(\delta,S)=0\).
4. The central case of Corollary 2.2(b) of STF II at \(V\): for \(z\) and
   \(\beta\) in `CV.ΔEunip` with \(z\beta\) outside `DV.Δ`,
   \(b^G_{\rm ell}(z\beta,S)=b^G_{\rm unip}(\beta,S)\). Arthur uses the
   formula only for such \(z\beta\): on `DV.Δ` the form
   \(f^{\mathcal E}_G\) vanishes because \(f\) is unstable.
5. The sum defining \(S^G_{\rm ell}(f,S)\) has finitely many nonzero terms.

### `EllipticUnipotentReductionStatement`

The conjunction of the two statements, with the same universe parameters.
