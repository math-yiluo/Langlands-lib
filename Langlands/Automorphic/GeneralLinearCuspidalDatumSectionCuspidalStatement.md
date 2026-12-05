# Sections of a cuspidal datum of GL_n are cuspidal along their parabolic

Module `Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalStatement` states, as
the proposition `GeneralLinearCuspidalDatumSectionCuspidalStatement` (namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`), that the sections of a cuspidal datum of
`GL_n` have vanishing constant terms along every standard parabolic strictly smaller than the
parabolic of the datum. The file states the proposition and does not prove it.

## Statement

Let `F` be a number field with compact adele quotient `𝔸_F / F` (the instance
`[CompactSpace (AdeleQuotient F)]`, which holds for every number field). Let `d : Fin k → ℕ`
with `∑ j, (d j + 1) = n`, let `B = cuspidalDatumShape d hd` be the block shape
`(d 0 + 1, …, d (k-1) + 1)` of `GL_n`, and let `S j : CuspidalOperatorRealization F (d j)` be
irreducible cuspidal automorphic realizations of the blocks `GL_{d j + 1}`. Let
`φ : GL_n(𝔸_F) → ℂ` be a section of the datum (`IsCuspidalDatumSection d hd S φ`, module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`): it has smooth archimedean slices, is
right invariant under an open subgroup of `GL_n(𝔸_f)`, has finite-dimensional span of right
translates by the standard maximal compact subgroup, is left invariant under the adelic
unipotent radical of the block parabolic of `B`, and its Levi slices at the points `k` of the
standard compact subgroup, divided by the half modulus, are finite linear combinations of
products `∏_j (S j)(v_j)(m_j)` of forms of the realizations.

The statement asserts that

`(GeneralLinearStandardFamily.family F n).IsCuspidalAlong (GeneralLinearStandardFamily.blockIndex F n B) (φ ∘ GeneralLinearGroupPoints.adelicHomeomorph F n)`.

Here `GeneralLinearStandardFamily.family F n` is the standard parabolic family of the group
scheme `GL_n` (diagonal torus, upper triangular minimal parabolic), `blockIndex F n B` is the
standard index of the block parabolic of `B`, and `adelicHomeomorph F n` identifies the adelic
points of the group scheme `GL_n` with the adelic matrix group. `IsCuspidalAlong P f` (module
`Langlands.Global.AdelicLeadingCuspidalComponents`) means that for every standard index
`Q < P` the constant term

`g ↦ ∫_{U_Q(F) \ U_Q(𝔸)} f(u g) du`

vanishes identically, for the quotient Haar measure of total mass one on the compact quotient.

## Mathematical content

The statement is the standard fact that a function on `U_P(𝔸) M_P(F) \ G(𝔸)` whose Levi slices
are cusp forms on `M_P` is cuspidal along `P` in the sense of Bernstein–Lapid's space
`𝒜^cusp_P`. For `GL_n` it can be proved as follows. If `Q < P`, then some block of `B` is cut by
`Q`, so `Q` lies in a standard parabolic `Q'` that splits exactly one block `GL_{n_j}` of `P` into
two blocks of sizes `a, b ≥ 1`. By transitivity of constant terms, the constant term along `Q` is
the constant term along `Q` of the constant term along `Q'`, so it suffices to treat `Q'`. The
radical `U_{Q'}` is the product of `U_P` and the unipotent radical of the `(a, b)` block
parabolic inside `GL_{n_j}`. Left invariance under `U_P(𝔸)` reduces the integral over
`U_{Q'}(F) \ U_{Q'}(𝔸)` to an integral over `a × b` matrices over `𝔸_F / F` of the Levi slice,
and in that slice only the factor `(S j)(v_j)` depends on the integration variable. Its integral
is the matrix constant term of the form `(S j)(v_j)` along the `(a, b)` block parabolic of
`GL_{n_j}`, which vanishes because `S j` is cuspidal (`CuspidalOperatorRealization.cuspidal`:
its forms lie in `cuspidalSubrepresentation`, whose members have vanishing matrix constant terms
`Langlands.Automorphic.constantTerm` along every standard maximal block parabolic, for the
normalized measure `matrixQuotientHaar`).
The comparison of the normalized quotient measure of the group scheme radical with
`matrixQuotientHaar` uses uniqueness of the Haar probability on the compact group of `a × b`
matrices over `𝔸_F / F`.

## Role

The vanishing asserted here supplies the hypothesis `IsCuspidalAlong` on the inducing section in
`exists_integral_compactHeightWavePacketGram` (module
`Langlands.Global.AdelicCompactHeightWavePacketGram`), which also takes `IsAutomorphicOn` and
`IsSplitComponentEquivariant` for each section. Those two hypotheses are separate claims with
further assumptions. Under `n > 0` and `IsTrivialOnSplitCentre` for every block realization `S j`,
with the supplied ambient smoothness datum `hsmooth` and adelic differential commutator `hcalc`,
the theorem `IsCuspidalDatumSection.isSquareIntegrableInducedForm_family` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable`) gives membership in the
square-integrable induced forms (Lapid's space `A²_P`) for the same standard parabolic; its
automorphy and equivariance conjuncts supply those two hypotheses of the Gram theorem, with the
corresponding choices of compact subgroup and ambient data. The split-centre hypothesis is not
needed for the vanishing stated here, but without it the equivariance hypothesis can fail: for
`F = ℚ` and `n = k = 1`, the section given by the idelic norm, a one-dimensional cuspidal
realization of `GL₁`, satisfies the statement trivially (there is no `Q < P`) but is not
split-component equivariant, since it takes the values `1` at the identity and `2` at the idele
with archimedean component `2` and finite component `1`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §II.1, p. 643. The datum consists of a standard Levi `M = GL(N₁) × ⋯ × GL(N_m)` and an
  irreducible subspace `V` of the cuspidal automorphic forms on `M(k) \ M(𝔸)`, and the induced
  representation `I(ρ, s)` is realized on functions `K → V`. Source
  `moeglin-waldspurger-1989-residual-spectrum`, PDF SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94` (printed page − 603 = PDF
  page).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), §6.2, pp. 201–202: the constant terms `C_{P,Q}` and the space
  `𝒜^cusp_P` of `φ ∈ 𝒜_P` with `C_{P,Q} φ = 0` for all `Q ⊊ P`. Source
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`.
