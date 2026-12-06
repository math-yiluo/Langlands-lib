# Conjugation of normalized root points by the simple Weyl words

The module `Langlands.GroupScheme.SplitExistence.SteinbergWeylConjugation` proves
facts about the rational points of a Chevalley group `G : D.ChevGroup k` over a
field \(k\), for a reduced root datum with a base. It uses the normalized root
points \(X_\gamma(t)\) (`G.steinbergX γ t`), the Weyl words

\[
w_\gamma(s) = X_\gamma(s)\,X_{-\gamma}(-s^{-1})\,X_\gamma(s)
\]

(`G.steinbergW γ s`) of the module `SteinbergPoints`, and the simple Weyl points
\(w_l\) (`G.weylPoint l`) of the module `Normalizing`. Here \(-\gamma\) is the
index `negIndex P γ`.

## Results

- `charOf_injective`: distinct lattice elements give distinct characters of the
  split torus.
- `torusPt_one`: the rational torus point `G.torusPt 1`, attached to the
  trivial homomorphism from the character lattice to the units, is the
  identity.
- `steinbergW_eq_opposite` (Tits's trijection):
  \(w_\gamma(a) = X_{-\gamma}(-a^{-1})\,X_\gamma(a)\,X_{-\gamma}(-a^{-1})\), from
  the rank-one homomorphism at \(\gamma\) and the identity
  \(\begin{pmatrix}1&0\\-a^{-1}&1\end{pmatrix}\begin{pmatrix}1&a\\0&1\end{pmatrix}\begin{pmatrix}1&0\\-a^{-1}&1\end{pmatrix}
  = \begin{pmatrix}1&a\\0&1\end{pmatrix}\begin{pmatrix}1&0\\-a^{-1}&1\end{pmatrix}\begin{pmatrix}1&a\\0&1\end{pmatrix}\)
  in \(\mathrm{SL}_2\).
- `steinbergW_opposite`: \(w_{-\gamma}(-a^{-1}) = w_\gamma(a)\).
- `steinbergW_simple_one`: at a simple root \(\alpha_i\), \(w_i(1)\) is the
  simple Weyl point \(w_i\).
- `conj_steinbergW_of_conj`: if conjugation by \(w\) sends \(X_\gamma(t)\) to
  \(X_\delta(ct)\) and \(X_{-\gamma}(t)\) to \(X_{-\delta}(ct)\) for all \(t\),
  with \(c^2 = 1\), then it sends \(w_\gamma(s)\) to \(w_\delta(cs)\). This is
  the computation in the proof of Steinberg's Lemma 22(b).
- `steinbergX_injective`, `steinbergX_mem`, `steinbergX_ne_one`: \(X_j\) is
  injective, lands in the root subgroup of the character of \(j\), and
  \(X_j(t) \ne 1\) for \(t \ne 0\).
- `exists_weylPoint_conj_steinbergX_sign`: the Library's
  `exists_weylPoint_conj_rootPt` restated for the normalized points: for each
  simple \(l\) and each root \(\gamma\) there is an integral sign \(\varepsilon\)
  with \(w_l X_\gamma(t) w_l^{-1} = X_{s_l\gamma}(\varepsilon t)\).
- `exists_weylPoint_conj_steinbergX`: one sign \(c\) with \(c^2 = 1\) serves
  both \(\gamma\) and \(-\gamma\):
  \(w_l X_\gamma(t) w_l^{-1} = X_{s_l\gamma}(ct)\) and
  \(w_l X_{-\gamma}(t) w_l^{-1} = X_{-s_l\gamma}(ct)\).
- `eq_or_eq_opposite_of_steinbergW_eq`: if \(w_{\gamma}(x) = w_{\gamma'}(y)\)
  then \(\gamma' = \gamma\) or \(\gamma' = -\gamma\).

## Proofs

For `exists_weylPoint_conj_steinbergX`, let \(\delta = s_l\gamma\), and let
\(\varepsilon_1, \varepsilon_2 \in \mathbb{Z}^\times\) be the signs given for
\(\gamma\) and \(-\gamma\) by `exists_weylPoint_conj_steinbergX_sign`. Write
\(c_1, c_2 \in k\) for their images in the field. Conjugating
\(w_\gamma(1)\) by \(w_l\) gives the element

\[
X_\delta(c_1)\,X_{-\delta}(-c_2)\,X_\delta(c_1)
\]

of the normalizer of the torus. Tits's trijection for \(w_{-\delta}(-c_2)\) shows
that \(X_\delta(c_2)\,X_{-\delta}(-c_2)\,X_\delta(c_2)\)
also lies in the normalizer. Both are normalizing opposite factor pairs around
the nonidentity point \(X_{-\delta}(-c_2)\) of the root subgroup of
\(-\delta\), so the uniqueness theorem
`RelativeRoot.IsOppositeFactorPair.eq` gives
\(X_\delta(c_1) = X_\delta(c_2)\). Injectivity of \(X_\delta\) gives \(c_1 = c_2\)
in \(k\). The common sign for both conjugation formulas is the unit of \(k\)
induced by \(\varepsilon_1\).

For `eq_or_eq_opposite_of_steinbergW_eq`, both Weyl words are normalizing points
inducing the reflections \(s_\gamma\) and \(s_{\gamma'}\) on the torus
(`isNormalizingPoint_steinbergW`). By `IsNormalizingPoint.unique` and injectivity
of the characters, the two reflections agree on the character lattice. Applied
to \(\gamma\), this gives \(-\gamma = \gamma - \langle\gamma,\gamma'^\vee\rangle\gamma'\),
so \(\gamma\) and \(\gamma'\) are linearly dependent, and reducedness
(`RootPairing.IsReduced.eq_or_eq_neg`) concludes.

## Source

R. Steinberg, *Lectures on Chevalley groups*, University Lecture Series 66,
AMS, 2016, registered as `steinberg-2016-lectures-chevalley-groups` with SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`, Chapter 3:
Lemma 19(a) (printed p. 22, PDF p. 35), Lemma 20(b) (printed p. 23, PDF p. 36),
and the proof of Lemma 22(b) (printed p. 24, PDF p. 37).
`exists_weylPoint_conj_steinbergX` is Lemma 20(b) for both \(\gamma\) and
\(-\gamma\), with the equality of signs \(c(\alpha,\beta) = c(\alpha,-\beta)\) of
Lemma 19(a).
