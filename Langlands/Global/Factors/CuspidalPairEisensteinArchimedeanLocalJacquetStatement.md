# The local two-block Jacquet integral at a real or complex place

The module states `Langlands.Global.ArchimedeanTwoBlockJacquetRealStatement` and
`Langlands.Global.ArchimedeanTwoBlockJacquetComplexStatement`, and their conjunction
`Langlands.Global.ArchimedeanTwoBlockJacquetStatement`. They are the local counterparts at
one real or one complex place of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md).
The module contains definitions and three propositions; it proves no theorem.

## Notation

Let `K` be `ℝ` or `ℂ` (the definitions take any `RCLike K`), let `r t : ℕ`,
\(n_1=r+1\), \(n_2=t+1\) and \(N=r+t+2\). The block shape is the published
`CuspidalPairEisenstein.blockShape r t`, so \(P=MU\) is the standard upper parabolic of
\(\mathrm{GL}_N(K)\) with Levi \(M=\mathrm{GL}_{n_1}\times\mathrm{GL}_{n_2}\). The compact group
is `Archimedean.unitaryCompact K N`, that is \(O(N)\) or \(U(N)\). The definitions are in the
namespace `Langlands.Global.CuspidalPairEisenstein.LocalJacquet`.

- `normalizedAbs K x` is \(|x|_K=\|x\|^{[K:\mathbb R]}\): the absolute value on \(\mathbb R\)
  and its square on \(\mathbb C\).
- `leviModulus K r t m` is
  \(\delta_P(m)=|\det m_1|_K^{\,n_2}\,|\det m_2|_K^{-n_1}\) for \(m=(m_1,m_2)\) in the Levi.
- `heightPower K r t s g` is \(H(g)^s=\exp\bigl((s/N)\log\delta_P(p)\bigr)\), where \(g=pk\)
  with \(p\in P(K)\), \(k\) unitary, and \(\delta_P(p)\) is the modulus of the Levi component
  `(blockShape r t).leviProjection K p`. The factorization exists by the Iwasawa
  decomposition. Two factorizations differ by an element of \(P(K)\cap K\), on which
  \(\delta_P\) is \(1\), so the value does not depend on the factorization chosen by the
  definition. If no factorization existed the definition would give \(1\). This is the
  local form of the published global `CuspidalPairEisenstein.heightPower`.
- `openCellWeyl K r t` is Shahidi's block Weyl representative
  \(w=\begin{pmatrix}0&I_{n_1}\\ I_{n_2}&0\end{pmatrix}\), and `openCellUnipotent K r t X`
  is \(u'(X)=\begin{pmatrix}I_{n_2}&X\\0&I_{n_1}\end{pmatrix}\) for
  \(X\in M_{n_2\times n_1}(K)\). Both are built from `Shahidi.blockWeyl` and
  `Shahidi.intertwiningUnipotent` with the same reindexing as the global
  `CuspidalPairEisenstein.openCellWeyl` and `CuspidalPairEisenstein.openCellUnipotent`.
- `openCellHaar K r t` is a Haar measure on \(M_{n_2\times n_1}(K)\) for its Borel σ-algebra.
- `normalizedSlice K r t f k` is the function \(m\mapsto\delta_P(m)^{-1/2}f(mk)\) on the Levi,
  and `leviProductSpan K r t W₁ W₂` is the complex span of the functions
  \((m_1,m_2)\mapsto W_1(m_1)W_2(m_2)\) with \(W_1\in W_1\), \(W_2\in W_2\).
- `IsInducedSection K r t W f` says that \(f\) is smooth on \(\mathrm{GL}_N(K)\) for its real
  Lie group structure (`ContMDiff` for `Archimedean.matrixModel K N`), is left invariant under
  \(U(K)\) (`(blockShape r t).unipotentSubgroup K`), has `normalizedSlice K r t f k ∈ W` for
  every unitary \(k\), and has a finite-dimensional span of right translates by the unitary
  group. As in the global statement, a vector-valued compact-picture section \(\Phi\) of
  normalized induction from \(W\) gives such an \(f\) by \(f(g)=\Phi(g)(1)\).
- `jacquetIntegrand K r t ψ f s X` is
  \(f(wu'(X))\,H(wu'(X))^s\,\overline{\psi\bigl(\sum_i u'(X)_{i,i+1}\bigr)}\). The
  superdiagonal sum of \(u'(X)\) is the corner entry \(X_{t,0}\).
- `HasRegularJacquetIntegral K r t ψ W s₀` says: there is \(f\) with
  `IsInducedSection K r t W f`, a function \(c\) meromorphic on \(\mathbb C\), analytic at
  \(s_0\) with \(c(s_0)\neq0\), and \(\sigma\in\mathbb R\), such that for
  \(\operatorname{Re}s>\sigma\) the integrand is integrable for `openCellHaar K r t` and its
  integral is \(c(s)\).

## Statements

`ArchimedeanTwoBlockJacquetRealStatement`: for all `r t`, real block lists `d₁ d₂` with
`realRank d₁ = r + 1` and `realRank d₂ = t + 1`, every `a : ℝˣ` and every `s₀ : ℂ`,
`HasRegularJacquetIntegral ℝ r t ψ_a W s₀` holds, where
`ψ_a x = (realScaledCharacter a).complex x` and `W` is the Levi product span of
`realWhittakerModel r d₁ a` and `realWhittakerModel t d₂ a`.

`ArchimedeanTwoBlockJacquetComplexStatement`: the same over `ℂ`, for lists of complex
characters with `d₁.length = r + 1` and `d₂.length = t + 1`, `a : ℂˣ`,
`ψ_a x = (complexScaledCharacter a).complex x` and the models `complexWhittakerModel`.

`ArchimedeanTwoBlockJacquetStatement` is the conjunction of the two.

The published `realWhittakerModel r d a` and `complexWhittakerModel r d a` are the spans of
the ranges of the Whittaker intertwiners of the compact-finite standard modules
`Automorphic.realStandardKFinite (r + 1) d` and `Automorphic.complexStandardKFinite (r + 1) d`
for the character \(u\mapsto\psi_a(\sum_i u_{i,i+1})\). Both inducing spaces use the same
\(\psi_a\), and the Jacquet integrand uses its conjugate. With these conventions the
Jacquet integral \(f\mapsto\int f(wu')\overline{\psi(u')}\,du'\) is a Whittaker functional
for \(\psi_a\) on the induced space: conjugation by \(w\) carries the upper unipotent group
of the Levi of the exchanged parabolic to that of \(M\) and preserves the character.

## Provenance

The statements are derived local formulations of Shahidi, *On certain L-functions*, Amer. J.
Math. 103 (1981), Proposition 3.2, p. 333 (PDF p. 38): for an archimedean field and a fine
non-degenerate representation \(\pi\) of \(M\), the induced representation is
non-degenerate, and its Whittaker functional, obtained from the analytically continued
principal-series Jacquet integral, is entire in the inducing parameter. The proof of
Theorem 5.1, pp. 351–352 (PDF pp. 56–57), uses that the archimedean local component
converges absolutely for \(\operatorname{Re}s\) large, coincides there with this functional,
and can be chosen nonzero at a given parameter. Shahidi, *Whittaker models for real groups*,
Duke Math. J. 47 (1980), Proposition 3.2 and Corollary 3.2, pp. 120–121 (PDF pp. 22–23),
obtain the induced Whittaker functional by composing the principal-series Jacquet functional
with the induced embedding.

Three choices are derived here and are not taken verbatim from the sources.

1. The inducing spaces are the exact Whittaker models of standard modules for arbitrary
   rank-correct parameters, not models of fine representations. Jacquet, *Archimedean
   Rankin–Selberg integrals* (2009), p. 4, records for every such generic induced
   representation a unique nonzero continuous Whittaker form (from Wallach's Theorem 15.4.1),
   which is the setting of the published `realWhittakerModel` and `complexWhittakerModel`.
   The intended proof embeds the standard modules into principal series and uses the
   continued principal-series Jacquet integrals, which are entire in all parameters; no
   fineness or unitarity is used.
2. The parameter is the single variable \(s\) of \(H^s\), with \(s_0\) arbitrary, and the
   conclusion asks for a meromorphic function regular and nonzero at \(s_0\). Entire
   continuation is the source's conclusion; the statement asks for no more than the global
   statement uses.
3. The sections are scalar compact-picture functions with slices in the span of products of
   the two models, and one section is sought for each \(s_0\), as in the global statement.

Registered sources

- `shahidi-1981-certain-l`, SHA-256 `66e7148a9c31eaf9318e7936141ae6083587fbf15e3e239af244826572483ea4`.
- `shahidi-1980-whittaker-real`, SHA-256 `dc8a3472b35e33290db480a7f8b9d32b42981fd19c36a79f179607979a2417af`.
- `jacquet-2009-archimedean-rankin-selberg`, SHA-256 `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
