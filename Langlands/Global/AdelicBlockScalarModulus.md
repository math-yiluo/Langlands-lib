# The parabolic modulus at block scalars and square-integrable block sections

Module `Langlands.Global.AdelicBlockScalarModulus` works with a standard block shape
`B = (n₁, …, n_m)` of `GL_n` over a number field `F` and the block parabolic scheme `P = M U`,
with Levi `M = GL_{n₁} × ⋯ × GL_{n_m}`. It evaluates the half modulus `δ_P^{1/2}` at Levi points
whose blocks are scalars. As a consequence, smooth `K`-finite sections induced from jointly
admissible cuspidal block realizations on which the positive real block scalars act trivially are
square-integrable induced forms in Lapid's space `A²_P`. The triviality condition cannot be
dropped: over `ℚ`, the spherical section induced from the unitary characters `|·|_𝔸^{i}` and
`|·|_𝔸^{-i}` of two `GL₁` blocks picks up the extra factor `e^{i}` at `diag(e, 1) ∈ A_M`, so it
is not split-component equivariant.

## Main declarations

- `parameterPower_halfModulus_of_blockScalar`: let `m ∈ M(𝔸)` be a Levi point whose block
  `i` is the scalar matrix `z_i · 1_{n_i}` for ideles `z_i`. Then
  `parameterPower F P (halfModulusParameter F P) m`, which is the scheme half modulus
  `δ_P(m)^{1/2}` built from the adjoint determinant character of `P`, equals the positive matrix
  half character `leviHalfCharacter F B` of the blocks of `m`. That character is
  `(∏_{i<j} |det m_i|^{n_j} / |det m_j|^{n_i})^{1/2}`.
- `splitEquivariant_of_fixedBlockScalars`: suppose each block realization `T i` is invariant
  under the positive real scalars `PositiveRealIdeles.full F z` (`z ∈ ℝ_{>0}`). Then every
  realized block section `f ∈ RealizedSections F B T`, read on the scheme points through
  `adelicHomeomorph F n`, satisfies Lapid's condition `IsSplitComponentEquivariant`:
  `φ(a g) = δ_P(a)^{1/2} φ(g)` for all `a` in the canonical split component `A_M` and all
  `g ∈ G(𝔸)`.
- `isSquareIntegrableInducedForm`: assume `n > 0` and that the additive adele quotient
  `F \ 𝔸_F` is compact (`[CompactSpace (AdeleQuotient F)]`). Assume the block realizations are
  cuspidal (`hcusp`), jointly admissible (`hadm`) and invariant under the positive real scalars
  (`hT`). Fix the ambient smoothness datum `hsmooth : SmoothOfRelativeDimension d` of the scheme
  `GL_n` and the adelic differential commutator `hcalc` built on it; these define the
  archimedean differential operators in the automorphy condition. Then every smooth `K`-finite
  section `f ∈ smoothCompactFiniteSections F B T`, read on the scheme points
  (`smoothSectionOnScheme F B T f`), satisfies `IsSquareIntegrableInducedForm` for the block
  parabolic, the standard maximal compact subgroup `standardCompactPoints F n`, the standard
  matrix representation and these data `hsmooth`, `hcalc`.
- Combinatorial helpers: `UpperEntries B` is the set of strictly block-upper matrix positions
  `(a, b)`, those whose block of `a` precedes the block of `b`; `Langlands.BaseChange.TwistedLocalDescent.coordinateBlock_index`
  recovers the block of a block index; `prod_upperEntries` regroups a product over
  `UpperEntries B` of quotients `x_{[a]} / x_{[b]}` into
  `∏_{i<j} (x_i / x_j)^{n_i n_j}`.

## Proofs

**Half modulus.** The proof uses the actual dual-number tangent points of the schemes. Under the
general linear coordinates, the tangent space `Lie U` at the identity is the set of matrices `X`
with `1 + εX` in the block unipotent radical. Reading off the strictly block-upper entries gives
an `A`-linear isomorphism `Lie U ≅ A^{UpperEntries B}` (private `radicalTangentCoordinates`). A
block scalar Levi point acts by conjugation, which multiplies the entry `(a, b)` by
`z_{[a]} / z_{[b]}`. So the determinant of the adjoint action on `Lie U` is the product of these
factors. The adjoint determinant of `P` splits as the determinant on `Lie U` times the determinant
on `Lie M` (`det_conjugation_centralizerToParabolic`). The determinant on `Lie M` is trivial
because `M` is connected reductive. `prod_upperEntries` and the norm of a scalar determinant turn
the idelic norm of the product into the matrix modulus `leviCharacter F B`. Taking the positive
square root gives the half modulus.

**Split equivariance.** Each block of a point of the canonical split component `A_M` is a
positive real scalar idele (`exists_matrixLeviPoint_eq_positiveScalar`). Write `g = q k` with `q`
in the parabolic and `k` in the standard compact subgroup. The section transforms on the left by
the parabolic half character and by the Levi coefficient functions
(`scalarSection_apply_mul`, `parabolicHalfCharacter_section`). The Levi coefficient functions
lie in the span of the products `∏_i (T i).toContinuous v_i (b_i)`, so by hypothesis they are
invariant under the positive real block scalars. The half-modulus identity above turns the
parabolic half character at `a` into `δ_P(a)^{1/2}`.

**Square integrability.** Automorphy on `U(𝔸) M(F) \ G(𝔸)` is
`AdelicBlockScalarSections.SchemeSection.isAutomorphicFunctionOn`. The infinite part of the
compact subgroup is identified by `standardCompactPoints_comap_ofInfinite`. Split equivariance is
the previous theorem. The integrability conjunct concerns the quotient
`[M] = A_M M(F) \ M(𝔸)` of the Levi points by the canonical split component and the rational
points (`RestrictionSplitCentre.CanonicalQuotient`, with its canonical measure). On `K × [M]`,
with the Haar probability measure on `K`, the function
`(k, m) ↦ δ_P(m)^{-1} |φ(m k)|²` must be integrable; this is Lapid's finiteness of
`∫_{A_M U(𝔸) M(F) \ G(𝔸)} |φ|²` in Iwasawa coordinates. It is
`AdelicBlockScalarSections.integrable_weightedSquare_of_cuspidal`: cuspidal coefficients are
bounded on norm-one Levi points.

## Origin

For the two-block shapes `blockShape r t`, the module `Langlands.Global.Factors.CuspidalPairBlockModulus` proves the
analogous half-modulus identity, and `Langlands.Global.Factors.CuspidalPairSquareIntegrableTwistProof`
proves split equivariance by the argument given above (as a private lemma). This module proves
both for every block shape. Its half-modulus calculation replaces the upper-right block
coordinates of the two-block case by the strictly block-upper coordinates `UpperEntries B`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §II.1, pp. 643–645. The induced representations `I(ρ, s)` from a unitary cuspidal
  representation `ρ` of a standard Levi `GL(N₁) × ⋯ × GL(N_m)` all share one compact carrier
  `I(ρ)`, a space of functions `K → V` with `V` the space of cuspidal forms of `ρ` (p. 643);
  the section with parameter `s` is the extension of `f ∈ I(ρ)` by `f(u m k) = δ_P(m)^{1/2}
  ∏_j |det m_j|^{s_j} ρ(m) f(k)`. Their pairing integrates over `K` the Hermitian product of
  `V`, itself an integral over the automorphic quotient of `M`. In the Library's normalization
  that quotient is `[M] = A_M M(F) \ M(𝔸)`, as in the square-integrability condition above. The
  theorem `isSquareIntegrableInducedForm` concerns the base sections, at `s = 0`, of `I(ρ)` in
  the Library's block model, under its hypotheses (in particular, the positive real block scalars
  act trivially on the block realizations). It places these sections in Lapid's space `A²_P`.
  A section at general `s` acquires on `A_M` the additional factor `∏_j |det a_j|^{s_j}`, as in
  Lapid's formula for `φ_λ`, so it is not itself in `A²_P` unless that factor is trivial. Source
  `moeglin-waldspurger-1989-residual-spectrum`, PDF SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94` (printed page − 603 = PDF
  page).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), §2, p. 311: the conditions defining `A^n_P` and `A²_P`. Source
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, volume PDF SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
  I.1.13, p. 18: `ρ_P` is the half-sum for the action on the radical, so `δ_P^{1/2} = m^{ρ_P}`.
  Source `moeglin-waldspurger-1995-spectral-decomposition`, file
  `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, SHA-256
  `f629f59c8774b80b155f60ef935ceccd4c5c5c1e87a1ea793baec0875749e770`.
