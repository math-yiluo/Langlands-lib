# The parabolic terms of the three geometric expansions

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, p. 18. The expansions the
terms come from are in *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`): Proposition 2.2 and §10 (Theorem 10.1).

## Arthur's definitions

Fix a minimal Levi subgroup \(M_0\) of \(G\). Let \(\mathcal L^0\) be the set
of proper Levi subgroups of \(G\) that contain \(M_0\), and let \(W^M_0\) be
the Weyl group of \((M,A_{M_0})\). For \(f\in\mathcal H(G_V,\zeta_V)\), Arthur
defines
\[
I_{\rm par}(f)=\sum_{M\in\mathcal L^0}|W^M_0||W^G_0|^{-1}
  \sum_{\gamma\in\Gamma(M,V,\zeta)}a^M(\gamma)I_M(\gamma,f),
\]
\[
I^{\mathcal E}_{\rm par}(f)=\sum_{M\in\mathcal L^0}|W^M_0||W^G_0|^{-1}
  \sum_{\gamma\in\Gamma^{\mathcal E}(M,V,\zeta)}a^{M,\mathcal E}(\gamma)
  I^{\mathcal E}_M(\gamma,f),
\]
\[
S^G_{\rm par}(f)=\sum_{M\in\mathcal L^0}|W^M_0||W^G_0|^{-1}
  \sum_{M'\in\mathcal E_{\rm ell}(M,V)}\iota(M,M')
  \sum_{\delta'\in\Delta(\widetilde M',V,\widetilde\zeta')}
  b^{\widetilde M'}(\delta')S^G_M(M',\delta',f).
\]
These are the terms with \(M\neq G\) in the geometric expansions of
\(I(f)\), \(I^{\mathcal E}(f)\) and \(S^G(f)\) (STF I, Proposition 2.2 and
Theorem 10.1). Here \(I_M(\gamma,f)\) is the invariant weighted orbital
integral, \(I^{\mathcal E}_M(\gamma,f)\) is its endoscopic analogue, and
\(S^G_M(M',\delta',f)\) is the stable distribution attached to an elliptic
endoscopic datum \(M'\) of \(M\) through its auxiliary datum
\(\widetilde M'\). The coefficient \(\iota(M,M')\) is the rational number
that Arthur attaches to the endoscopic datum \(M'\) of \(M\) in STF I.

## The Lean structures

The weighted distributions and the Weyl group orders come from the
invariant trace formula, so the structures record them as data. The
coefficients are the global coefficients of the Library.

- `LeviEndoscopicTerm TV` is a datum \(M'\in\mathcal E_{\rm ell}(M,V)\). It
  records the auxiliary group \(\widetilde M'\) (`aux`, quasisplit by
  `quasiSplit`) with its central torus \(\widetilde C'\) and character
  \(\widetilde\zeta'\). It also records the test space, distribution basis
  and coefficient families of \(\widetilde M'\) at \(V\), the coefficient
  `iota` \(=\iota(M,M')\), and, for each \(\delta'\) in the stable basis
  `basis.Δ` \(=\Delta(\widetilde M',V,\widetilde\zeta')\), the linear form
  `stableWeighted δ'` \(=S^G_M(M',\delta',\cdot)\) on the test space `TV` of
  \(G\).
- `LeviTerm TV` is a Levi subgroup \(M\in\mathcal L^0\). It records the
  group `M` with a `GlobalLeviEmbedding M G`, its central torus identified
  with that of \(G\) (`center`) and a character `character` compatible with
  \(\zeta\) (`respects`). It also records the test space, distribution basis
  and coefficient families of \(M\) at \(V\) and the order `weylCard`
  \(=|W^M_0|\). For \(\gamma\) in the basis `basis.Γ` it records the linear
  forms `weighted γ` \(=I_M(\gamma,\cdot)\) and `endoscopicWeighted γ`
  \(=I^{\mathcal E}_M(\gamma,\cdot)\) on `TV`. Finally it records the finite
  type `Endo` of the data in \(\mathcal E_{\rm ell}(M,V)\) and the map `endo`
  from `Endo` to these data.
- `ParabolicTerms TV` records the finite type `Levi` standing for
  \(\mathcal L^0\), the term `term M` of each \(M\), and the order `weylCard`
  \(=|W^G_0|\).

## The parabolic forms

For `Par : ParabolicTerms TV`:

- `Par.weylRatio M` is \(|W^M_0||W^G_0|^{-1}\) as a complex number.
- `Par.invariantTerm M f γ` is \(a^M(\gamma)I_M(\gamma,f)\). Here
  \(a^M(\gamma)\) is `coefficients.a γ` of \(M\), the ordinary orbital
  coefficient of the coefficient families of \(M\).
- `Par.endoscopicTerm M f γ` is \(a^{M,\mathcal E}(\gamma)
  I^{\mathcal E}_M(\gamma,f)\), with `coefficients.aEnd γ` of \(M\).
- `Par.stableTerm M e f δ'` is \(b^{\widetilde M'}(\delta')
  S^G_M(M',\delta',f)\). The coefficient is the stable orbital coefficient
  `coefficients.stable orbital` of \(\widetilde M'\).
- `Par.invariantPar f`, `Par.endoscopicPar f` and `Par.stablePar f` are
  \(I_{\rm par}(f)\), \(I^{\mathcal E}_{\rm par}(f)\) and
  \(S^G_{\rm par}(f)\). The sums over \(M\) and \(M'\) are finite sums. The
  sums over basis elements are `finsum`s over the whole basis.
- `Par.FiniteAt f` says that every inner sum over basis elements has
  finitely many nonzero terms at \(f\).

The inner sums run over the whole basis `basis.Γ` of \(M\). This follows the
Library's convention for coefficients: the coordinates `coefficients.a` are
finitely supported functions on the whole basis. The terms of
\(\Gamma(M,V,\zeta)\) are therefore picked out by the coefficients, not by
the range of summation. The same convention is used by
`CoefficientFamilies.invariantTerm` in
`Langlands.Stabilization.Geometric.GeometricForms`.

A `finsum` is zero when its support is infinite. In STF I the inner sums
have finitely many nonzero terms for each \(f\). `FiniteAt` states this
property, and a statement that uses these forms can assume it.
