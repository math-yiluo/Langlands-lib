# Real intertwining integrals for `GL_r(ℝ)` and `GL_r(ℂ)`

Module `Langlands.Representation.RealReductive.Instances.IntertwiningGeneralLinear`,
namespace `Langlands.RealReductive`. It specializes the statements of
`Langlands.Representation.RealReductive.IntertwiningStatements` to the linear groups of
`Langlands.Representation.RealReductive.Instances.GeneralLinear`:

- `glReal r : RealReductiveGroup (Matrix (Fin r) (Fin r) ℝ) (Langlands.GeneralLinear r ℝ)`,
  the group `GL_r(ℝ)` with `†` the transpose;
- `glComplex r : RealReductiveGroup (Matrix (Fin r) (Fin r) ℂ) (Langlands.GeneralLinear r ℂ)`,
  the group `GL_r(ℂ)` as a real group, with `†` the conjugate transpose.

Both are linear, so the covering is the trivial one, `MonoidHom.id`.

## Statements

- `GLRealIntertwiningStatement r` is `RealIntertwiningStatements (glReal r) (MonoidHom.id _)`:
  for every parabolic pair `P` of `GL_r(ℝ)`, every continuous representation `σ` of
  `M = ⁰Z_G(A)` on a finite-dimensional complex normed space `E` (in a universe `u₂`) and
  all `w, w₁, w₂ ∈ N_K(𝔞)`, the standard intertwining integrals converge on a translate of
  the positive cone (`ParabolicPair.IntertwiningConvergence`), continue meromorphically on
  the smooth vectors in the compact picture with singularities on a locally finite family of
  affine root hyperplanes (`ParabolicPair.IntertwiningMeromorphicContinuation`), and compose
  when the lengths add (`ParabolicPair.IntertwiningComposition`), for every Haar measure,
  with the Borel structure on `GL_r(ℝ)`.
- `GLComplexIntertwiningStatement r` is the same for `glComplex r`.

The universe parameters of `RealIntertwiningStatements` are `0` for the algebra, the group
and the covering group, and `u₂` for the representation space.

For the minimal parabolic pair (`𝔞` the real diagonal matrices and `H₀` a diagonal matrix
with strictly decreasing entries), `M` is the group of diagonal matrices with entries `±1`
for `GL_r(ℝ)`, and the diagonal matrices with entries of absolute value `1` for `GL_r(ℂ)`;
the induced representations are the principal series, and `N_K(𝔞)` consists of the monomial
matrices in `O(r)`, resp. `U(r)`. These descriptions are not proved here.

## Theorems

`glRealIntertwiningStatement_of` and `glComplexIntertwiningStatement_of`: the three general
statements `RealIntertwiningConvergenceStatement`,
`RealIntertwiningMeromorphicContinuationStatement` and `RealIntertwiningCompositionStatement`,
at universes `0, 0, 0, u₂`, imply the statement for every `r`. The proof is
`realIntertwiningStatements_of` with `isFiniteCentralCover_id`.

## Source

Wallach, *Real Reductive Groups I* (1988), Examples 2.1.2 (1) and (3), printed p. 42:
`GL(n, ℝ)` and `GL(n, ℂ)` are real reductive groups. Knapp, *Representation Theory of
Semisimple Groups* (1986), Ch. VII: the intertwining operators `A_S(w, σ, ν)` ((7.20),
printed p. 177), their convergence (Proposition 7.8, p. 181), composition (Proposition 7.10,
p. 182) and meromorphic continuation on `C^∞` vectors for minimal parabolic subgroups
(Theorem 7.12 and Corollary 7.13, pp. 184–185). Here they are stated for the reductive
groups `GL_r(ℝ)` (which is not connected) and `GL_r(ℂ)`, for all parabolic pairs, in the
form of `Langlands.Representation.RealReductive.IntertwiningStatements`.
