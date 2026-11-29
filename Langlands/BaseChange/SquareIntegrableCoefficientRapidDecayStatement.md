# Rapid decay of the coefficients of square-integrable representations of GL_n

Lean module: `Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayStatement`. The file
states the proposition `SquareIntegrableCoefficientRapidDecayStatement.{u, uV}` and does not
prove it.

## The statement

Let `F : Type u` be a nonarchimedean local field (any characteristic), `n : ℕ`,
`G = GL_n(F)` (`GeneralLinear n F`), and `π` a representation of `G` on a complex vector space
`W : Type uV` with `IsSquareIntegrable π` (module `Langlands.JacquetLanglands.EssentiallySquareIntegrable`:
for every Haar measure on the Borel central quotient `G ⧸ Z`, `π` is admissible, has a unitary
central character, and its absolute matrix coefficients are square-integrable on `G ⧸ Z`). The
conclusion is

`HarishChandraSchwartz.HasRapidlyDecreasingCoefficientsOn (minorSphericalWeight F n)
  (matrixHeight F n) (determinantNorm F n).ker π`

(module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientCutoff`): for every vector
`v`, every smooth functional `ℓ` and every real `r` there is a real `c` with

`|ℓ(π(g) v)| ≤ c · minorSphericalWeight(g) · (1 + matrixHeight(g))^(-r)`

for all `g ∈ G` with `|det g| = 1`. The weight and the height are those of the module
`Langlands.BaseChange.GeneralLinearSchwartzWeights`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, literature ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (printed page numbers; the
PDF page is the printed page minus 234). In I.1, printed p. 238, `F` is a nonarchimedean local
field with finite residue field and `G` a connected reductive group.

- I.1, printed p. 239: `G¹ = ⋂_{χ ∈ Rat(G)} Ker |χ|_F`.
- III.1, printed p. 263: an admissible representation with a unitary central character is
  square-integrable if all its coefficients are square-integrable on `A_G \ G`.
- Corollary III.1.2, printed p. 263: if `π` is square-integrable, then for every `f ∈ A(π)` and
  every `r ∈ ℝ` there is `c > 0` with `|f(g)| ≤ c Ξ(g)(1 + σ(g))^{-r}` for all `g ∈ G¹`.

Correspondence:

- For `GL_n` the rational characters are the powers of `det`, so `G¹ = ker |det|`, the kernel of
  `determinantNorm F n`, and the largest split central torus `A_G` is the center `Z`, so
  Waldspurger's square-integrability is `IsSquareIntegrable` (the Library predicate quantifies
  over all Haar measures on `G ⧸ Z`, which differ by positive scalars).
- `A(π)` is the span of the coefficients `g ↦ ⟨π(g) v, v̌⟩`; the proposition is stated for these
  pure coefficients, with `v̌ = ℓ` a smooth functional, which by linearity is the same as for all
  of `A(π)`. A real constant `c` in place of `c > 0` is an equivalent requirement.
- `σ` is `matrixHeight F n`, Waldspurger's height for the standard embedding (I.1, printed
  p. 242). `Ξ` is replaced by `minorSphericalWeight F n`; by I.1 (4) and Lemma II.1.1 (printed
  pp. 241 and 251), as explained in `GeneralLinearSchwartzWeights.md`, the two are comparable up
  to factors `(1 + σ)^d`, so the bounds for all `r` are equivalent.

The Library also states Corollary III.1.2 on the rational points of an affine group scheme
(`RationalSquareIntegrableRapidDecayStatement` in
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecay`), with the
actual spherical function `rationalXi` and height `rationalHeight`; the present proposition is
its form for the matrix group `GL_n(F)` and the predicate `IsSquareIntegrable` used for `GL_n`.
