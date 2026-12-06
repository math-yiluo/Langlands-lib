# Existence in the Jacquet–Langlands relation by unitary normalization

Let `F` be a nonarchimedean local field of characteristic zero, `D` a
finite-dimensional central division algebra over `F` with its module topology
and `n` with `Module.finrank F D = n^2`.

- `exists_isJacquetLanglandsSmoothPair_of_squareIntegrable`: if every
  irreducible square-integrable representation of `GL_n(F)` has a partner on
  `Dˣ`, so has every irreducible essentially square-integrable `A`. By definition
  `A₀ = |det|^(-s) ⊗ A` is square-integrable for some real `s`; a partner `B₀` of
  `A₀` gives the partner `|Nrd|^s ⊗ B₀` of `A` by `IsJacquetLanglandsPair.twist`.
- `isOpen_ker_of_hasScalarCharacter` applies
  `Classification.HasScalarCharacter.isOpen_ker` to the continuous scalar map
  `Fˣ → Dˣ` and the nonzero carrier of an irreducible representation.
- `exists_isJacquetLanglandsSmoothPair_of_unitary`: if every irreducible
  admissible representation of `Dˣ` with unitary central character has a partner
  on `GL_n(F)`, so has every irreducible admissible `B`. Its central character
  `ω` satisfies `‖ω(z)‖ = |z|^r` (`exists_norm_eq_fieldNormUnits_rpow`); with
  `t = r / n`, `B₀ = |Nrd|^(-t) ⊗ B` has central character `unitaryPart ω r`
  of absolute value one since `coefficientNorm_scalar` gives `Nrd(z) = z^n`
  on scalar units. A partner `A₀` of `B₀` gives the partner `|det|^t ⊗ A₀`
  of `B`.

The Théorème principal of Deligne–Kazhdan–Vignéras (printed p. 34) is stated
for classes that are square-integrable in the sense of §A.4.c, condition D1:
the restriction to `G°` has square-integrable coefficients (printed p. 63).
For `GL_n(F)`, a twist by `|det|^s` does not change the restriction to `G°`,
so these classes include the nonunitary twists. The real-power twists above
extend the unitary-normalized transfer inputs to the full scope of the
relation. Badulescu 2002 (`math0201117.tex`, lines 3562–3574) uses the same
untwisting step in his positive-characteristic proof.
