# Compact discriminant bound for irreducible admissible characters of `GL_n`

`CompactCharacterDiscriminantBoundStatement` states that the character of
an irreducible admissible representation of `GL_n(F)`, weighted by the
square root of the absolute Weyl discriminant, is bounded on the regular
semisimple points of every compact set. It is the local boundedness clause
of Harish-Chandra's Theorem 16.3, specialized to `GL_n` and written as an
estimate on compact sets.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero
(`[Field F] [ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F] [CharZero F]`) and `n` a natural number.
Let `ρ` be a complex representation of `GeneralLinear n F` on a carrier
`V : Type uV` that is admissible (`hρ : IsAdmissible ρ`) and irreducible
(`ρ.IsIrreducible`). For every compact set `K ⊆ GeneralLinear n F` the
statement asserts a real constant `C` such that

`‖c‖ · |D(g)|^{1/2} ≤ C`

for every `g ∈ K` with `IsRegularSemisimple g` and every complex number
`c` with `HasCharacterValue ρ hρ g c`. In Lean the left side is
`‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g))`.
The universes `u` of the field and `uV` of the representation carrier are
independent. The constant may depend on `F`, `n`, `ρ` and `K`.

The conventions are those of
`SquareIntegrableCharacterDiscriminantBoundStatement`:

- `GeneralLinear n F` carries the topology of the units of the matrix
  algebra over the local-field topology of `F`. The three `haveI` lines
  install the Hausdorff, locally compact and totally disconnected
  structures of `Langlands.Group.GL.LocalFieldTopology`, which
  `HasCharacterValue` requires. Compactness of `K` refers to this
  topology.
- `weylDiscriminant g` (`Langlands.BaseChange.WeylIntegrationData`) is the
  coefficient of `X^n` in the characteristic polynomial of `Ad(g) - 1` on
  the matrix algebra, where `Ad(g) X = g X g⁻¹`.
- `LocalField.residueNormalizedAbsoluteValue F` is the absolute value
  normalized by the residue field cardinality `q`, so a uniformizer has
  absolute value `q⁻¹`.
- `IsRegularSemisimple g` (`Langlands.JacquetLanglands.RegularElliptic`)
  says that the characteristic polynomial of `g` is separable.
- `HasCharacterValue ρ hρ g c` (`Langlands.JacquetLanglands.LocalCharacter`)
  says that for every Haar measure `μ` on `GL_n(F)` there is an open
  neighbourhood `U` of `g` with `Θ_ρ(f) = c ∫ f dμ` for every test function
  `f` supported in `U`. Here `Θ_ρ = Character.distribution μ ρ hρ` is the
  distribution character, the trace of the finite-rank operator
  `ρ(f) = ∫ f(x) ρ(x) dμ(x)`. Such a value is unique
  (`HasCharacterValue.unique`).
- `IsAdmissible ρ` (`Langlands.Representation.Smooth.Definitions`) says
  that `ρ` is smooth and that the vectors fixed by each open subgroup form
  a finitely generated, hence finite-dimensional, space.
  `Representation.IsIrreducible` is Mathlib's algebraic irreducibility:
  `V` is nonzero and has no invariant subspace other than `0` and `V`.

The statement bounds only the values that exist. It does not assert that a
character value exists at each regular semisimple point; that is the local
constancy clause of the same theorem. For `n = 0` the group has a single
element and a character value there is unique, so a constant `C` exists
trivially.

This file states the proposition and does not prove it.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, with a preface and notes by Stephen DeBacker and Paul J. Sally,
Jr., University Lecture Series 16, American Mathematical Society (1999),
Theorem 16.3 (Theorem 1), printed p. 1 (PDF p. 16) and printed p. 75
(PDF p. 90). The source has literature ID
`harish-chandra-1999-admissible-invariant-distributions` and SHA-256
`d68d7fde0036e7236eaf84d356b1d793bd15b0109d1aaf5787ca4bf47fe6bb19`.

There `Ω` is a p-adic field of characteristic zero, `G` the group of
`Ω`-rational points of a connected reductive `Ω`-group, and `G'` the set of
points `x ∈ G` with `D_G(x) ≠ 0`. The theorem reads:

> Let `Θ_π` denote the character of an admissible and irreducible
> representation of `G`. Then `Θ_π` is a locally summable function on `G`
> which is locally constant on `G'`. Moreover, the function
> `|D_G|^{1/2} Θ_π` is locally bounded on `G`.

The theorem covers every irreducible admissible representation, with no
square-integrability or temperedness hypothesis. The statement here takes
`G = GL_n(F)` and keeps only the last clause.

### Comparison of the conventions

- **Discriminant.** In §17 (printed p. 75, PDF p. 90) the notes define
  `D_G(x)` as the coefficient of `t^ℓ` in `det(t - Ad(x) + 1)`, where `ℓ` is
  the rank of `G`. For `GL_n` the rank is `n`, and `det(t - Ad(x) + 1)` is
  the characteristic polynomial of `Ad(x) - 1`. Hence `D_G = weylDiscriminant`.
- **Regular set.** If `g` has eigenvalues `λ_1, …, λ_n` in an algebraic
  closure, then `Ad(g)` has the eigenvalues `λ_i λ_j⁻¹`. The characteristic
  polynomial of `Ad(g) - 1` is therefore `X^n ∏_{i ≠ j} (X - (λ_i λ_j⁻¹ - 1))`,
  and `D(g) = ∏_{i ≠ j} (1 - λ_i λ_j⁻¹)`. So `D(g) ≠ 0` exactly when the
  eigenvalues are pairwise distinct, that is, when the characteristic
  polynomial of `g` is separable. The source's `G'` is the set of points where
  `IsRegularSemisimple` holds.
- **Absolute value.** The notes take their terminology from Harish-Chandra's
  earlier work and do not restate the normalization of `|·|`.
  Harish-Chandra's 1970 notes fix the absolute value
  of `Ω` by `d(ax) = |a| dx` for a Haar measure `dx` on `Ω`
  (Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by
  G. van Dijk, Lecture Notes in Mathematics 162, Springer (1970), §2,
  footnote 1, printed p. 8 (PDF p. 13); literature ID
  `harish-chandra-1970-harmonic-analysis-reductive-p-adic-groups`, SHA-256
  `ee1c9f81c8b1dc9e6c4d8d4831fde6ac5bc8ebf74417fd54f114923ef5cda248`). This
  is the residue-normalized absolute value. The Library theorem
  `Langlands.BaseChange.map_mul_residueAbsolute` proves the same scaling
  law for `residueNormalizedAbsoluteValue` and every additive Haar measure.
- **Character function.** The function `F_π` that represents `Θ_π` is
  locally constant on `G'`. Rescaling the Haar measure rescales both
  `Θ_π(f)` and `∫ f F_π dx` by the same factor, so `F_π` does not depend on
  that choice. Near a point `g ∈ G'` it has a constant value, and that value
  is a character value at `g` in the sense of `HasCharacterValue`, for every
  Haar measure. By uniqueness, every `c`
  with `HasCharacterValue ρ hρ g c` equals `F_π(g)`. Bounding all such `c` is
  therefore bounding `|F_π(g)|`.
- **Representations.** The notes call a representation admissible when it
  is smooth and every compact open subgroup has a finite-dimensional space
  of fixed vectors. `IsAdmissible` asks this for every open subgroup. The
  two conditions agree on `GL_n(F)`, because every open subgroup contains a
  compact open subgroup and so has fewer fixed vectors. Every invariant
  subspace of a smooth representation is smooth, so algebraic irreducibility
  agrees with irreducibility among smooth representations.

### From local boundedness to the compact estimate

By local boundedness, every `x ∈ G` has an open neighbourhood `U_x` and a
constant `C_x` with `|D(y)|^{1/2} |F_π(y)| ≤ C_x` for every `y ∈ U_x ∩ G'`.
A compact set `K` is covered by finitely many of the `U_x`. The largest of
their constants (or `0` when `K` is empty) bounds `|D(g)|^{1/2} |F_π(g)|`
for every regular semisimple `g ∈ K`. Since each character value at `g`
equals `F_π(g)`, this is the displayed estimate.

## Use in the literature

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in W. H. Barker and P. J. Sally (eds.), *Harmonic
Analysis on Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), §3,
Proposition 4, printed pp. 107–108 (PDF pp. 118–119). The proof of the
bound for tempered characters writes a regular element of a Cartan
subgroup as `a c t_i` with `c t_i` in a compact subset of a Levi subgroup
`M`. It then uses that `|D_M(c t_i)|^{1/2} |Θ_τ(c t_i)|` is bounded by a
fixed constant for the irreducible constituents `τ` of the normalized
Jacquet module, which is this compact estimate for `M`. The source has
literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256
`c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

## Relation to other statements

`SquareIntegrableCharacterDiscriminantBoundStatement` has the same
conventions and bounds `‖c‖ |D(g)|^{1/2}` on the whole regular semisimple
set, under the stronger hypothesis that `ρ` is square-integrable modulo the
center. It gives no estimate for representations that are not
square-integrable. The present statement concerns every irreducible
admissible representation, but only on compact sets.
