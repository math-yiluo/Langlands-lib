# Uniform compactness of windowed twisted conjugators

The module `Langlands.BaseChange.EllipticWindowCompactness` proves
`exists_compact_windowed_twistedConjugators`: the elements `x` of the determinant window that
twist-conjugate some element of a compact set of σ-elliptic elements into a fixed compact set
form a relatively compact set.

## Statement

Let `F` be a nonarchimedean local field (`[ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]`), `E` a field with `[Algebra F E] [TopologicalSpace E]
[IsTopologicalRing E] [IsModuleTopology F E]`, `σ : E ≃ₐ[F] E` and `l, n : ℕ` with
`IsCyclicAlgebra σ l` and `0 < n`. Let `Y, C ⊆ GL_n(E)` be compact, with every `y ∈ Y`
σ-elliptic (`IsSigmaElliptic σ l y`, module `Langlands.BaseChange.Norm`). Then there is a
compact `K ⊆ GL_n(E)` such that every `x` with `determinantWindow F (n * l) x ≠ 0`, that is
`0 ≤ ord_F N_{E/F}(det x) < n l`, and with `x⁻¹ y x^σ ∈ C` for some `y ∈ Y`, lies in `K`.
Here `x^σ = entrywiseAut σ n x`.

## Proof

1. *A compact shell.* The private lemma `exists_compact_shell` takes an `F`-basis of a
   finite-dimensional `F`-vector space `X` with its module topology (here the matrix algebra
   `M_n(E)`) and the set
   `D` of vectors whose coordinates lie in the closed unit ball of `F`, at least one of them
   of valuation one. `D` is compact, does not contain `0`, and for every nonzero `m` some power
   `ϖ^k m` of the uniformizer `ϖ = uniformizerUnit F` lies in `D`.
2. *Compactness of the normalized conjugators.* The set
   `S = {(m, y, c) : y m^σ = m c}` is closed in `M_n(E) × GL_n(E) × GL_n(E)`, so the projection
   `P` of `(D × Y × C) ∩ S` to the matrix coordinate is compact. Every `m ∈ P` is nonzero, so it
   is invertible by `isUnit_of_sigmaElliptic_intertwines` (module
   `Langlands.BaseChange.EllipticTwistedIntertwiner`). The inclusion `GL_n(E) → M_n(E)` is an
   open embedding (`isOpenEmbedding_unitsVal_of_finiteAlgebra`, module
   `Langlands.BaseChange.TwistedCharacter.MatrixHaarChart`) and `P` lies in its image, so the
   preimage `P'` of `P` in `GL_n(E)` is compact.
3. *Normalizing by central scalars.* Let `z ∈ GL_n(E)` be the scalar matrix `ϖ`
   (`baseChange F E n (GeneralLinear.scalar (uniformizerUnit F))`). It is central and fixed by
   `σ` (`entrywiseAut_baseChange`), and its norm determinant order is `n l`
   (`determinantNormOrder_baseChange_scalar_uniformizer`, module
   `Langlands.BaseChange.DeterminantWindowOrbit`, with `[E : F] = l`). If `x⁻¹ y x^σ = c` with
   `y ∈ Y`, `c ∈ C`, choose `k` with `ϖ^k x ∈ D` (the private lemma `baseChange_scalar_mul_val`
   identifies `z^k x` with `ϖ^k x` as matrices); then `g = z^k x` satisfies
   `y g^σ = g c`, so `g ∈ P'`.
4. *Back to the window.* `scalarOrderWindowHomeomorph` (module
   `Langlands.BaseChange.ScalarOrderWindowQuotient`), applied to the order homomorphism
   `determinantNormOrder F` (locally constant by `isLocallyConstant_determinantNormOrder`) and
   to `z`, identifies the window `{x : 0 ≤ ord_F N_{E/F}(det x) < n l}` with
   `GL_n(E) / ⟨z⟩`. Composing the quotient map with the inverse homeomorphism gives a
   continuous map `r : GL_n(E) → GL_n(E)` with values in the window, constant on cosets of
   `⟨z⟩` and equal to the identity on the window. Take `K = r(P')`. For `x` as in the
   statement, `x` lies in the window (`determinantWindow_eq_ite`) and `r(x) = r(z^k x)`, so
   `x = r(g) ∈ K`.

## Sources and provenance

The statement and its proof are formulated for this Library. They supply the compactness,
uniform in the element near a σ-elliptic `δ`, that the smearing step of the proof sketch in
`Langlands/BaseChange/SupercuspidalCoefficientEllipticOrbitalStatement.md` requires; the
statement is used in this way by `supercuspidalCoefficientEllipticOrbital` (module
`Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbital`). The twisted conjugacy
`x⁻¹ y x^σ`, the norm and the association with elements of `GL_n(F)` follow Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*, Mém. SMF
124 (2011), I.2.2, printed pp. 11–12, and elliptic elements are defined in I.2.3, printed
p. 13.
