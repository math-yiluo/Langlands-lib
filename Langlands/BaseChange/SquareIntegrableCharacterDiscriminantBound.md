# Discriminant bound for the character of a square-integrable representation, proof

The module `Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBound` proves the
proposition `Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement.{u, uV}`
of `Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement` as the theorem
`Langlands.BaseChange.squareIntegrableCharacterDiscriminantBound`. The statement is used
unchanged and no hypothesis is added. The universes `u` of the field and `uV` of the
representation carrier are independent.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero (`Field F`, `ValuativeRel F`,
`TopologicalSpace F`, `IsNonarchimedeanLocalField F`, `CharZero F`) and `n` a natural number.
Give `GL_n(F) = GeneralLinear n F` the topology of `LocalFieldTopology`. Let `ρ` be an
irreducible complex representation of `GL_n(F)` on a carrier `V` that is square-integrable
modulo the center (`IsSquareIntegrable ρ`). Then there is a real `C` with

`‖c‖ · √|D(g)| ≤ C`

for every regular semisimple `g ∈ GL_n(F)` (`IsRegularSemisimple g`) and every local character
value `c` of `ρ` at `g` (`HasCharacterValue ρ hρ.isAdmissible g c`). Here `D = weylDiscriminant`
is the Weyl discriminant and `|·|` the normalized absolute value
`LocalField.residueNormalizedAbsoluteValue F`.

## Source

- L. Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
  in *Harmonic Analysis on Reductive Groups* (W. Barker and P. Sally, eds.), Progress in
  Mathematics 101, Birkhäuser, 1991, §3, Proposition 4 and its proof, printed pp. 107–108 (PDF
  pp. 118–119). For a tempered irreducible admissible representation `π` and a Cartan subgroup
  `T ⊂ G`, the proof gives constants `c = c(T)` and `r = r(T)` with
  `|D_G(γ)|^{1/2} |Θ_π(γ)| ≤ c (1 + ‖γ‖)^r` for `γ ∈ T_reg`, and its last sentence notes that
  one can take `r = 0`. The statement above is this bound with `r = 0` for `G = GL_n(F)` and
  `π` square-integrable modulo the center, made uniform over the whole regular semisimple set.
  The Lean proof does not pass through temperedness or through Cartan subgroups: it follows
  the steps of Clozel's proof directly, as described below.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes
  by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, Theorem 16.3,
  printed p. 75: the local boundedness of `|D|^{1/2} Θ_π`, the input that Clozel's argument
  uses on compact sets.

## Proof

The theorem is proved by

```
intro F _ _ _ _ _
exact squareIntegrableCharacterBoundReduction F (compactCharacterDiscriminantBound.{u, uV} F)
```

It combines two theorems of the Library.

- `Langlands.BaseChange.squareIntegrableCharacterBoundReduction` (module
  `Langlands.BaseChange.SquareIntegrableCharacterBoundReduction`) proves
  `SquareIntegrableCharacterBoundReductionStatement.{u, uV}`. For each field `F` as above, this
  statement derives the conclusion of the target statement from the **compact bound** for `F`:
  for every `s`, every irreducible admissible representation `τ` of `GL_s(F)` on a carrier in
  universe `uV`, and every compact `K ⊆ GL_s(F)`, `‖c‖ · √|D(g)|` is bounded over the regular
  semisimple `g ∈ K` and the character values `c` of `τ` at `g`. That module follows Clozel's
  proof for the standard block parabolics of `GL_n`. It moves a regular semisimple element
  into the contracting part of a Levi subgroup (`Jacquet.exists_slope_reduction`), compares
  the character with that of the normalized Jacquet module (Casselman's theorem), bounds the
  central exponents of a square-integrable representation (`squareIntegrableJacquetScalarBound`),
  and applies the compact bound to the block representations of each Jacquet composition
  factor.
- `Langlands.BaseChange.compactCharacterDiscriminantBound` (module
  `Langlands.BaseChange.CompactCharacterDiscriminantBoundProof`) proves
  `CompactCharacterDiscriminantBoundStatement.{u, uV}`, Harish-Chandra's Theorem 16.3 for
  `GL_s` in the form of the compact bound, quantified over all fields `F` as above.

After `intro F _ _ _ _ _` introduces the field and its five instance arguments, the goal is
the conclusion of the reduction statement for `F`. The term
`compactCharacterDiscriminantBound.{u, uV} F` is exactly the hypothesis of the reduction
statement for `F`: both are stated with the same instances on `GL_s(F)`, the same predicates
`IsRegularSemisimple` and `HasCharacterValue`, and the same carrier universe `uV`. Applying
`squareIntegrableCharacterBoundReduction F` to it closes the goal.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
