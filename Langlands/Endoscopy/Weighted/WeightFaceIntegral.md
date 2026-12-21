# Integrating the decomposed weight over a compact open subgroup

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809, substitutes the decomposition of the weight
\[
v^G_M(\tilde\psi(g')\nu_F x)=\sum_{Q\in\mathcal F(M)}\ \sum_{S'}
d^Q_{M'}(M,S')\,v^{S'}_{M'}(g')\,
u^G_Q\bigl(H_Q(\tilde\psi(g')\nu_F x)-\psi(H'_{Q'}(g'))_L\bigr)
\]
into his formula (13). This splits \(J_{v'}\) into integrals
\(J_{v',Q,S'}\). In each one he writes \(g'=r'u'n'_Fy'\) (formula (14)), and
integrates the factor \(u^G_Q\) over \(x\in G_{d,v}\) (integral (15)). The
elements \(r'\) and \(u'\) of \(Q'(F)\) drop out of (15), and on p. 1809 he
evaluates it as \(\chi(H'_{Q'}(n'_Fy'))\).

This module integrates the decomposition over \(x\) and evaluates the result.
It combines `CentralizerChambers.weight_vertex_map_mul` (module
`CentralizerChambers`), which identifies the weight of the local vertices at
\(\psi(g')y\) with `splitDescentWeight` (module `WeightSplitDescent`), with
`CentralizerChambers.integral_faceHeight` (module `FaceHeightDifference`),
which evaluates the integral of the factor of one face.

## Notation

`C : CentralizerChambers B B' ψ i i' R' R b a` is the chamber data of the
ambient group `G` (Levi `M`, roots `R'` on \(b=\mathfrak a_M\)) and of the
centralizer `G'` (Levi `M'`, roots `R ⊆ R'` on \(a=\mathfrak a_{M'}\)). The
factor of a face `Q` at `(g', y)` is
`splittingFunction R' b Q (faceHeight R' b (C.differenceHeight g' y) Q)`,
Waldspurger's \(u^G_Q\) at the height difference
\(H_Q(\psi(g')y)-\psi(H'_{Q'}(g'))_L\). Integrals over subsets of \(G(F)\)
are for `RationalLie.groupHaar B`.

## Local constancy and integrability

- `CentralizerChambers.isLocallyConstant_differenceHeight`: for fixed `g'` and
  a chamber `P`, `y ↦ C.differenceHeight g' y P` is locally constant. It is
  the height `H_P(ψ(g') y)` (locally constant by
  `LocalParabolic.locallyConstant_height`, module `FacetHeightMass`, and
  composed with the continuous left translation) minus a constant, in the
  coordinates `C.coord`. Off the chambers it is `0`.
- `CentralizerChambers.isLocallyConstant_faceHeight`: the same for
  `y ↦ faceHeight R' b (C.differenceHeight g' y) Q`, which is the previous
  function at a fixed chamber or `0`.
- `CentralizerChambers.integrableOn_splittingFunction_faceHeight`: the factor
  of a face at `(g', s x)` is integrable in `x` over a compact measurable set.
  It is locally constant, hence continuous, and the Haar measure is finite on
  compact sets.

## Invariance under the face parabolic

- `CentralizerChambers.FacePair C Q`: the data of a face `Q` that its factor
  needs. It consists of Levi groups `L`, `L'` with embeddings `j : L ⟶ G` and
  `j' : L' ⟶ G'`, a `ParabolicPair` `pair` (`Q` in `G`, `Q'` in `G'`), and
  inclusions `levi : M ⟶ L`, `levi' : M' ⟶ L'`. It also carries the
  conditions of `CentralizerChambers.integral_faceHeight`:
  - `chamber`: `Q` lies in a chamber of `(R', b)`;
  - `height`, `height'`: the heights for `Q` and `Q'` are those for the
    chamber pair `C.pair (C.faceChamber chamber)` restricted along `levi` and
    `levi'`;
  - `square`: `C.levi ≫ levi = levi' ≫ pair.levi`;
  - `coord`: heights of `M` vanishing on the rational characters of `L` have
    coordinates in \((\mathfrak a_Q)^\perp\), with
    \(\mathfrak a_Q\) = `faceSpace R' b Q`.

  The two invariance theorems below take these conditions as separate
  arguments; `integral_weight_vertex_eq_sum_heightCharacter` takes a
  `FacePair` for each face.
- `CentralizerChambers.splittingFunction_faceHeight_map_mul`: under
  `HeightDifferenceInvariantStatement` (module `LeadingHeight`), for
  `G'` connected reductive and `c ∈ Q'(F)`, the factor of `Q` at
  `(c g', y)` equals the factor at `(g', y)`. Proof: by
  `CentralizerChambers.faceHeight_differenceHeight` and `faceSplitting_comp`,
  both sides are `faceSplitting` of the height difference of the face pair
  (via `ParabolicPair.heightDifference_eq_comp`), and that height difference is
  invariant under `Q'(F)` by the hypothesis.
- `CentralizerChambers.integral_splittingFunction_faceHeight_map_mul`: the
  same for the integrals over any set `K` of `x` of the factor at
  `(c g', s x)` and `(g', s x)`. In Waldspurger's (15), \(r'u'\in Q'(F)\)
  drops out in this way.

## The integral of the weight

- `CentralizerChambers.integral_weight_vertex_map_mul`: assume
  `SplittingAtZeroStatement` (module `HeightSplitting`), that `R'`, `R` are
  root sets with Levi spaces `b ≤ a` and `R ⊆ R'`, and that `K` is compact and
  open. Assume also the positivity hypotheses of `weight_vertex_map_mul`: the
  ambient heights at \(\psi(g')sx\) for every \(x\in K\), and the restricted
  and centralizer heights of `g'`. Assume finally that the offsets `ξ Q` are
  transverse. Then
  \[
  \int_K v^G_M(\psi(g')sx)\,dx=\sum_{Q\in\mathcal F(M)}
  \Bigl(\sum_{S'}d^Q_{M'}(M,S')v^{S'}_{M'}(g')\Bigr)
  \int_K u^G_Q\bigl(H_Q(\psi(g')sx)-\psi(H'_{Q'}(g'))_L\bigr)\,dx .
  \]
  Here \(v^G_M\) is `arthurWeight volume` of the vertices
  `C.ambient.vertex C.vertexMap`, and the inner sum over `S'` is
  `descentWeight` at the centralizer heights of `g'`. Proof: on `K` the
  integrand is `splitDescentWeight` by `weight_vertex_map_mul`. Each face term
  is a constant times an integrable function, so the integral of the finite
  sum is the sum of the integrals.
- `CentralizerChambers.integral_weight_vertex_eq_sum_heightCharacter`: assume
  in addition `HeightDifferenceInvariantStatement`, that `G'` is connected
  reductive, and that `K` is a compact open subgroup. For each face `Q` let
  `D Q` be a `FacePair`, and suppose \(g'=c_Q h_Q\) with \(c_Q\in Q'(F)\) and
  \(\psi(h_Q)s=t_Q s k_Q\) with \(k_Q\in K\). The elements \(c_Q\), \(h_Q\),
  \(t_Q\), \(k_Q\) may depend on `Q`. Then
  \[
  \int_K v^G_M(\psi(g')sx)\,dx=\operatorname{mes}(K)\sum_{Q\in\mathcal F(M)}
  \Bigl(\sum_{S'}d^Q_{M'}(M,S')v^{S'}_{M'}(g')\Bigr)\,
  \chi_Q\bigl(H'_{Q'}(h_Q)\bigr),
  \]
  where \(\chi_Q\) is `ParabolicPair.heightCharacter` of `(D Q).pair` for
  the translate \(t_Qs\) and the function
  `faceSplitting R' b Q (D Q).levi C.coord` of \(u^G_Q\). The sum runs over
  `(faces R' b).attach`, because `D Q` depends on the membership of `Q`. In
  Waldspurger's notation \(c_Q=r'u'\), \(h_Q=n'_Fy'\), \(s=\nu_F\), and
  \(t_Q=\mu_F\) is the element of his (17), so the relation for \(h_Q\) is
  \(\tilde\psi_{F,d'}(n'_Fy')\nu_F=\mu_F\nu_F x_1\). Proof: the previous
  theorem, then `integral_faceHeight` for each face at the point \(h_Q\) and
  \(c_Q\), rewritten with \(g'=c_Qh_Q\).

Waldspurger performs the change of variables \(g'=r'u'n'_Fy'\) inside the
integral over \(T'_{X'}\backslash G'_{d'}\) of (13). This module does not
treat that integral. It gives the integrand of each \(J_{v',Q,S'}\) after
integration in \(x\), at any point admitting such a factorization.
