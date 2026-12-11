# Index functions from regularized central measures

Module `Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureStatement`,
statement `Langlands.RealReductive.IndexFunctionFromRegularizedMeasureStatement`. Nothing is
proved here.

An index function is a smooth bi-`K`-finite function whose trace on every admissible
representation of finite length is the Dolbeault index `I(V; E)`. Labesse (1991,
Propositions 4 and 5) obtains it by regularizing the index measure `φ_E dk` on `K`. This
statement records that reduction as an implication between statements of the Library.

## Statement

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`,
`IndexFunctionFromRegularizedMeasureStatement R` is the implication: if

- `RegularizedMeasureExistenceStatement R`: under the hypotheses on `G` below, a continuous
  `K`-finite class function `φ` on `K` such that `φ dk` has trace `0` on every irreducible
  admissible representation on which the Casimir element `Ω` acts by a scalar other than `c`
  has the traces of a smooth, compactly supported, bi-`K`-finite function `f` with support
  in any given neighbourhood `W` of `K`, on every admissible representation of finite
  length;
- `IndexMeasureTraceStatement R`: for a Hermitian grading `Hg` and a finite-dimensional
  representation `σ_K` of `K` with differential `σ`, the measure `φ_E dk`
  (`φ_E = R.indexDensity Hg σK`) has trace `I(V; E)` (`Hg.dolbeaultIndex ρ dπ σK σ`) on every
  admissible `V`, and the Dolbeault cochain spaces are finite-dimensional;
- `IndexDensityStatement R`: `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)` on `K`, and
  `φ_E` is continuous (for continuous matrix coefficients), a class function and
  `K`-finite on `K`,

then `IndexFunctionExistenceStatement R`: under `R.IsConnectedRealPoints`,
`ConnectedSpace G` and `R.zeroGroup = ⊤`, for every Hermitian grading `Hg`, every
finite-dimensional `σ_K` on `E` with differential `σ` (`R.IsKTypeDifferential σK σ`),
every Haar measure `μ` on `R.zeroGroup` and every neighbourhood `W` of `K`, there is a
smooth, compactly supported, bi-`K`-finite `f` with support in `W` whose integrated operator
on every admissible `V` of finite length is trace class with trace `I(V; E)`.

The universe levels of the four statements agree: `u` for `𝔸`, `v` for `G`, `w` for the
Hilbert spaces of the representations of `G`, and `w₂` for the space `E`.
`RegularizedMeasureExistenceStatement` involves no space `E` and `IndexDensityStatement` no
Hilbert space, so they carry three of the four levels.

## Mathematical content

The index density `φ_E` is itself a continuous `K`-finite class function on `K`, and by
`IndexMeasureTraceStatement` the measure `φ_E dk` has trace `I(V; E)` on every admissible
`V`. The reduction must produce the vanishing hypothesis of
`RegularizedMeasureExistenceStatement`, which `φ_E` need not satisfy for a single value `c`.
Write `E` as the direct sum of the eigenspaces `E_c` of the `𝔨_ℂ`-part of the Casimir
element. Each `E_c` is a representation of `K` with differential, `φ_E` is the sum of the
`φ_{E_c}` by the formula of `IndexDensityStatement`, and on an irreducible `V` on which `Ω`
acts by `c' ≠ c` the index `I(V; E_c)` vanishes (the Casimir vanishing of Dolbeault
cohomology). So each `φ_{E_c} dk` satisfies the hypothesis with the value `c`; the sum of the
functions it yields is an index function for `E`. The hypotheses on `G` are those of
`RegularizedMeasureExistenceStatement` and `IndexFunctionExistenceStatement`, the same in
both.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, Propositions 4 and 5. Labesse states the result for the Euler–Poincaré
measures of the representations of `K`; the Library uses the Dolbeault form of the index.
