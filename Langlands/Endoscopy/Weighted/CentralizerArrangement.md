# The actual root arrangements of the centralizer descent

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, pp. 142–144 (the spaces \(\mathfrak a_{\tilde M}\subset
\mathfrak a_R\), the extension of the quadratic form, the coefficients
\(d^{\tilde G}_R(\tilde M,L)\) and the lemma of p. 143), and §4.4, pp. 146–147
(the decomposition \(x=luk\) and \(v^{Q_L}_R(x)=v^{L}_R(l)\)).

The setting is that of `Langlands.Endoscopy.Weighted.CentralizerRealization`
and `Langlands.Endoscopy.Weighted.CentralizerFace`: a twisted hyperspecial
Levi model `T`, a point `P` of finite order prime to \(p\) with connected
centralizer \(D\), a model `C` of \(D\) in good position, and a Levi subgroup
`L` of \(D\) (written \(R\) in the source) with \(T^*\subset R\subset M_\eta\).

## The arrangement

`CentralizerArrangement L` collects the Euclidean data on which both weights
of §4.3 are computed:

- `E`, with its inner product (fields `normed`, `inner`,
  `finiteDimensional`, declared instances);
- `Rr' : RootRealization i' R'`, the relative roots `R'` of a split torus
  `A₀'` of `G`, and `V' : LeviTorus Rr' m T.δ.hom T.leviAction`, the torus
  \(A_{\tilde M}\), whose subtorus space is
  \(\mathfrak b=\mathfrak a_{\tilde M}\);
- `Rr : RootRealization i₀ R`, the relative roots `R` of a split torus `A₀`
  of \(D\), and `V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)`, the
  torus \(A_R\), whose subtorus space is \(\mathfrak a=\mathfrak a_R\);
- `g : V'.torus ⟶ V.torus` with `compat` (\(A_{\tilde M}\to A_R\to M\) is the
  map of `V'`) and `vector_eq` (a cocharacter of \(A_{\tilde M}\) has the same
  vector in both realizations), which gives \(\mathfrak a_{\tilde M}\subset
  \mathfrak a_R\);
- `orthogonal`: the cocharacters of \(A_R\) on which every \(\theta\)-fixed
  character of \(M\) vanishes are orthogonal to \(\mathfrak a_{\tilde M}\);
- `rootSet'`, `rootSet`: `R'` and `R` are root systems for the inner product
  of `E` (`IsRootSet`);
- `leviSpace'`, `leviSpace`: \(\mathfrak a_{\tilde M}\) is a Levi space of
  `R'` and \(\mathfrak a_R\) one of `R` (`IsLeviSpace`);
- `central`: \(\mathfrak a_{\tilde G}\subset\mathfrak a_D\), as
  `centralSpace R' ≤ centralSpace R`;
- `reflections'`, `reflections`: `Rr'.RealizesReflections` and
  `Rr.RealizesReflections`. The orthogonal reflection in each realized root
  of `R'` (resp. `R`) is the action of a rational point of the normalizer of
  `A₀'` in `G` (resp. of `A₀` in \(D\)).

Except for `reflections'` and `reflections`, these are the hypotheses of
`twistedWeight_eq_descentWeight_of_centralizerHeight` that concern only the
realizations. The two reflection fields tie the inner product to the groups
by recording the Weyl invariance of the form. The weight formula below does
not use them. The source of all the fields is the normalization of W4 §1 (p. 120): a
positive definite form on \(X_*(T)\otimes\mathbb R\), invariant under
\(\theta\) and the normalizer of \(T\), restricted to
\(\mathfrak a_{\tilde M}\). W4 §4.3 (p. 143) extends it to
\(\mathfrak a_R\) "with the same properties". An invariant form makes the
relative roots a root system. W4 (p. 137, after [KS] 1.3) notes that the
restrictions of the roots to the fixed torus of \(\hat\theta\) form a root
system. Weyl invariance makes \(\mathfrak a_M\) orthogonal to the coroots of
\(M\), which is `orthogonal`. The realizations of `G` and of \(D\) may have
different ranks: the auxiliary roots of `RootRealization` fill the
orthogonal complements of the two cocharacter spaces in `E`, so that
`IsLeviSpace` and `centralSpace` are computed inside each of them.

`CentralizerArrangementStatement` states that every `L` admits a
`CentralizerArrangement` (all universes `u v w w'` as in
`CentralizerHeightStatement`). This file states it and does not prove it.
The structure fixes no particular form on \(\mathfrak a_{\tilde M}\): the
statement asserts that some inner product with these properties exists.

## Results

In namespace `CentralizerArrangement`, for `A : CentralizerArrangement L`:

- `subtorusSpace_le`: \(\mathfrak a_{\tilde M}\subset\mathfrak a_R\), from
  `vector_eq`.
- `exists_transverseOffset hP`: from `WeightProjectionStatement`, an
  admissible section exists, that is, a transverse offset \(\xi\)
  (`IsTransverseOffset`) for \(\mathfrak a_{\tilde M}\subset\mathfrak a_R\).
  The hypotheses of the projection statement come from `rootSet`,
  `leviSpace`, `central`, `centralSpace_le_of_isLeviSpace leviSpace'` and
  `subtorusSpace_le`.
- `twistedWeight_eq_sum_leviWeight hF hW hP hξ UD hK ho CH hCH FLv UL hKL hoL`:
  **the weight formula of §4.4**. Its inputs are:
  - actual heights `CH` on `G` and \(D\) (`CentralizerHeightData.IsActual`);
  - for each Levi space \(L'\) of \(\mathfrak a_R\) (`leviSpaces`), a
    `FaceLevi` for the face \(Q_{L'}\) chosen by \(\xi\), which is
    `descentSection R b (centralSpace R') ξ L'` with
    \(b=\mathfrak a_{\tilde M}\);
  - units `UL` with \(K_{L'}=K_\eta\cap L_{Q_{L'}}(F)\).

  It gives actual face heights `FL` on every \(L_{Q_{L'}}\)
  (`LeviFaceHeightData.IsActual`). Let \(x\in D(F)\) be a point whose
  negative heights on both sides are positive orthogonal sets, and take any
  decompositions \(x=l_{L'}u_{L'}k_{L'}\), with \(u_{L'}\) in the unipotent
  radical of the face and \(k_{L'}\in K_\eta\). Then
  \[
  v_{\tilde M}(x)=\sum_{L'} d^{\tilde G}_R(\tilde M,L')\,
  v^{L_{Q_{L'}}}_R(l_{L'}),
  \]
  with `dDescent` for the coefficients. The proof rewrites the left side by
  `CentralizerHeightData.twistedWeight_eq_descentWeight`, unfolds
  `descentWeight`, and replaces each summand by the face identity
  `leviWeight_eq_of_faceLevi`, whose actual face heights are chosen for all
  \(L'\) at once.

`exists_actual_descentWeight hArr hHt hW hP L UD hK ho` combines
`CentralizerArrangementStatement`, `CentralizerHeightStatement` and
`exists_transverseOffset`. It gives an actual arrangement, an admissible
section and actual heights, and the lemma of p. 143 holds for them at every
point of \(D(F)\) whose two negative heights are positive orthogonal sets.
The hypotheses of the lemma on the realizations are thus discharged by the
existence statements.

The weight theorems still assume `WeightHullStatement` and
`WeightProjectionStatement` (hypotheses `hW`, `hP`) and the positivity of
the negative heights at \(x\).

[KS] Kottwitz, Shelstad, *Foundations of twisted endoscopy*, Astérisque 255
(1999).
