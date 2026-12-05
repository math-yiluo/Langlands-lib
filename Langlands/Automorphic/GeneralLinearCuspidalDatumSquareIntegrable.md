# Sections of a cuspidal datum of GL_n are square-integrable induced forms

Module `Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable` places the sections of
a cuspidal datum of `GL_n` over a number field `F` in Lapid's space `A²_P`
(`IsSquareIntegrableInducedForm`). It does so for two presentations of the parabolic: the
block parabolic scheme of the datum's block shape, and the standard parabolic of the same shape
in the standard parabolic family `GeneralLinearStandardFamily.family F n`. The second
presentation is the input format of the Library's general results on standard parabolic
families.

Throughout, `d : Fin k → ℕ` with `∑ j, (d j + 1) = n` is the shape of the datum,
`B = cuspidalDatumShape d hd` is the block shape `(d 0 + 1, …, d (k-1) + 1)`, and
`S j : CuspidalOperatorRealization F (d j)` are the cuspidal realizations of the blocks. The
predicate `IsCuspidalDatumSection d hd S φ` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`) says that `φ : GL_n(𝔸) → ℂ` has
smooth archimedean slices, is right invariant under an open subgroup of `GL_n(𝔸_f)`, has
finite-dimensional span of right translates by the standard maximal compact subgroup, is left
invariant under the adelic unipotent radical of the block parabolic, and that its Levi slices at
the points `k` of the standard compact subgroup, divided by the half modulus, are finite linear
combinations of products `∏_j (S j)(v_j)(m_j)` of forms of the realizations. As there, the
number field carries the instance `[CompactSpace (AdeleQuotient F)]`.

## Main declarations

In the namespace `Langlands.Global.GeneralLinearStandardFamily`, for an arbitrary block shape
`B` of `GL_n`:

- `isSquareIntegrableInducedForm_blockIndex B rho hsmooth hcalc φ hφ`: if `φ` on the points
  of the group scheme `GL_n` is a square-integrable induced form for the block parabolic
  `blockParabolicHom` with unipotent radical `blockUnipotentInclusion F B` and Levi
  `blockLeviInclusion F B`, then it is one for the standard parabolic
  `(family F n).p (blockIndex F n B)` of the family, with its unipotent radical and Levi. Both
  use the standard maximal compact subgroup `standardCompactPoints F n` and the same supplied
  matrix representation `rho` of `GL_n`, smooth structure
  `hsmooth : SmoothOfRelativeDimension e (GL_n).X.hom` and adelic differential commutator
  `hcalc : AdelicDifferentialCommutator F GL_n hsmooth`, which enter the automorphy condition
  of `IsSquareIntegrableInducedForm`.

In the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`, for a cuspidal datum:

- `datumRealizations d hd S`: the realizations `(S j).realization`, indexed by the blocks of
  `cuspidalDatumShape d hd`.
- `IsCuspidalDatumSection.mem_realizedSections`: a section of the datum lies in
  `RealizedSections F B (datumRealizations d hd S)`.
- `IsCuspidalDatumSection.finiteSmoothSection`, `finiteSmoothSection_isFiniteVector`,
  `smoothSection`: the section as an element of the finite-smooth realized sections and of
  `smoothCompactFiniteSections`. Its orbit span under right translation by the archimedean
  standard compact subgroup injects into the span of the translates by the full standard
  compact subgroup, which `IsCuspidalDatumSection` makes finite-dimensional.
- `IsCuspidalDatumSection.smoothSectionOnScheme_smoothSection`: the scheme section of
  `smoothSection` is `φ ∘ adelicHomeomorph F n` (by definition).
- `IsCuspidalDatumSection.isSquareIntegrableInducedForm hn hS hφ hsmooth hcalc`: assume
  `hn : 0 < n` and `hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)` (the forms of each
  `S j` are invariant under left multiplication by positive archimedean scalar ideles), and let
  `hφ : IsCuspidalDatumSection d hd S φ`. Then for every supplied smooth structure
  `hsmooth : SmoothOfRelativeDimension e (GL_n).X.hom` and adelic differential commutator
  `hcalc : AdelicDifferentialCommutator F GL_n hsmooth`, the function
  `φ ∘ adelicHomeomorph F n` is a square-integrable induced form for the block parabolic of
  `B`, with the standard compact subgroup, the standard matrix representation of `GL_n`,
  `hsmooth` and `hcalc`.
- `IsCuspidalDatumSection.isSquareIntegrableInducedForm_family hn hS hφ hsmooth hcalc`: under
  the same hypotheses and with the same `hsmooth` and `hcalc`, the same function is a
  square-integrable induced form for the standard parabolic
  `(family F n).p (blockIndex F n B)`.

## Proofs

**Change of presentation.** The two parabolics are closed subgroups of `GL_n` with the same
subgroup functor: `range_p_blockIndex` (module
`Langlands.Global.GeneralLinearStandardParabolicFamily`) identifies the range of the family
parabolic with `blockParabolic` of the block weight, and `isRepresentedBy_blockParabolic`
identifies the range of `blockParabolicHom` with the same subgroup functor
(`blockParabolic_blockShapeWeight`). `IsClosedSubgroup.sourceIsoOfRangeEq` then gives an
isomorphism `eP` of the parabolic group schemes over `GL_n`. The same argument for the Levi
subgroups (`range_l_comp_p_blockIndex`, `isRepresentedBy_blockLevi`,
`blockLevi_blockShapeWeight`) gives `eM` over `GL_n`; since `blockParabolicHom` is a
monomorphism, `eM` and `eP` commute with the two Levi inclusions. The unipotent radicals have
equal ranges in `GL_n` (`range_iU_comp_p_blockIndex`, `isRepresentedBy_blockUnipotent`,
`blockUnipotent_blockShapeWeight`). These are the hypotheses of the Library's
`squareIntegrablePresentationTransport`, which transports `IsSquareIntegrableInducedForm`.

**Datum sections.** The conditions of `IsCuspidalDatumSection` are, after unfolding, the
conditions defining `RealizedSections`, its finite-smooth vectors and
`smoothCompactFiniteSections` for the realizations `datumRealizations d hd S`; the Levi
coefficient span of the datum is the realized coefficient space of these realizations. The
realizations are cuspidal (`CuspidalOperatorRealization.cuspidal`) and jointly admissible
(`CuspidalOperatorRealization.isJointlyAdmissible`). Triviality on the positive split centre
gives invariance under the positive real scalar ideles `PositiveRealIdeles.full F z`, which are
positive archimedean scalars (`CuspidalPairPoles.isPositiveArchimedeanScalar_positiveRealIdeles`).
So `AdelicBlockScalarModulus.isSquareIntegrableInducedForm` applies to `smoothSection`. Its
scheme section is `φ ∘ adelicHomeomorph F n`. The family version follows by the change of
presentation.

## Origin

The passage from a section to `smoothCompactFiniteSections` follows the Library's
two-block argument in `Langlands.Global.Factors.CuspidalPairSchemeAutomorphy`
(`isSection_mem_realizedSections`, `finiteSmoothSection_isFiniteVector`, `smoothSection`),
here for every block shape of a cuspidal datum. The change of presentation follows the use of
`squareIntegrablePresentationTransport` with isomorphisms obtained from equal subgroup ranges.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §II.1, pp. 643–645. For a standard Levi `M = GL(N₁) × ⋯ × GL(N_m)` and a unitary cuspidal
  representation `ρ` of `M(𝔸)` on a space `V` of cuspidal forms, Mœglin and Waldspurger
  realize the induced representations `I(ρ, s)` on functions `K → V` (p. 643). They work with
  a fixed unitary central character `ξ` of `Z_G(𝔸)` (introduction, p. 605, and §II.1,
  p. 643), and give the Hermitian product of `V` by integration over `M(k) \ M(𝔸)`, the
  pairing of `I(ρ, -s̄)` with `I(ρ, s)` being `∫_K ⟨f'(k), f(k)⟩ dk`. Since `ρ` is unitary,
  `|v|` is invariant under the split centre `A_M` of `M` for `v ∈ V`, so for `v ≠ 0` this
  integral is finite only when it is taken modulo `A_M`. In the split-centre normalization used
  here, the Levi pairing is integration over `[M] = A_M M(F) \ M(𝔸)`. The squared norm of a
  section is then the integral of `δ_P(m)⁻¹ |φ(m k)|²` over `K × [M]`, the condition in the
  definition of `IsSquareIntegrableInducedForm` (Lapid's `A²_P`, below).
  The central character of `ρ` on the positive real scalars of block `j` is a unitary
  character `|det|^{i t_j}`, `t_j ∈ ℝ`, and twisting block `j` by `|det|^{-i t_j}` replaces
  `ρ` by a representation whose blocks are trivial on the positive split centre and replaces
  `s` by `s + i (t_j)_j`. Mœglin and Waldspurger take `s` in
  `X(M) = {s ∈ ℂ^m ; ∑_j N_j s_j = 0}` (p. 644), and the shifted parameter stays in `X(M)`
  exactly when `∑_j N_j t_j = 0`; this holds when the central character of `ρ` is already
  trivial on the positive real scalars of `GL_n`. The hypothesis `IsTrivialOnSplitCentre`
  is the normalization after this twist, and under it `isSquareIntegrableInducedForm_family`
  places the sections of the datum in `A²_P`. Source
  `moeglin-waldspurger-1989-residual-spectrum`, PDF SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94` (printed page − 603
  = PDF page).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), §2, p. 311: the conditions defining `A²_P`. Source
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, volume PDF SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
