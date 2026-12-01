# Gamma factors of the irreducible admissible representations of a split simple algebra

Module `Langlands.Automorphic.SplitSimpleAlgebraGammaExists`, namespace
`Langlands.Automorphic.DivisionHeckeClass` (auxiliary declarations in the sub-namespace
`SplitGamma`). It states the proposition `SplitSimpleAlgebraGammaExistsStatement` and proves it
(`splitSimpleAlgebraGammaExists`).

In words: let `F` be a finite extension of `ℚ_p` and `B` a central simple `F`-algebra of degree
`n` that is isomorphic to the matrix algebra `M_n(F)`. Every irreducible admissible
representation `π` of `Bˣ` has, for every nontrivial additive character `ψ` of `F`, a nonzero
local Godement–Jacquet gamma factor: a rational function of `q^(-s)` that carries the zeta
integrals of the coefficients of `π` to those of the contragredient. This is the case `B = M_n(F)`
of the functional equation of Godement–Jacquet (1972), Theorem 3.3, for local fields of
characteristic `0`.

The theorems depend on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Relation to `SimpleAlgebraGammaExistsStatement`

The proposition is `SimpleAlgebraGammaExistsStatement` (module
`Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`) with one more hypothesis on `B`:

`Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`,

that is, there is an `F`-algebra isomorphism from `B` to the algebra of `n × n` matrices over
`F`. It is placed after the hypotheses `Algebra.IsCentral`, `IsSimpleRing` and
`Module.finrank F B = n ^ 2`; every other hypothesis, the conclusion, and the order of the
quantifiers are those of `SimpleAlgebraGammaExistsStatement`. The proposition
`NonsplitSimpleAlgebraGammaExistsStatement` (module
`Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement`) has the complementary
hypothesis `IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`; a case distinction on
the existence of the isomorphism derives `SimpleAlgebraGammaExistsStatement` from the two. This
module does not contain that derivation.

## Library notation

* `F : PadicField p` is a finite extension of `ℚ_p` (module `Langlands.LocalField.Definitions`)
  and `TF : F.TopologicalData` gives it its local-field topology. `TF.residueCardinality` is the
  cardinality `q` of the residue field and `TF.normalizedAbs` the normalized absolute value
  (module `Langlands.LocalField.Normalization.Definitions`).
* `B` has its module topology over `F` (`moduleTopology F.Carrier B`) and its Borel σ-algebra;
  `Bˣ` has Mathlib's topology of units.
* `UnitaryAdditiveCharacter F.Carrier` is a continuous unitary additive character of `F`
  different from `1` (module `Langlands.HarmonicAnalysis.Basic`).
* `Langlands.IsAdmissible π` (module `Langlands.Representation.Smooth.Definitions`) says that
  every vector is fixed by an open subgroup of `Bˣ` and that the fixed vectors of each open
  subgroup form a finite-dimensional space; `π.IsIrreducible` is Mathlib's irreducibility.
* `biSmoothMatrixCoefficients π` (module `Langlands.Representation.GodementJacquet.Zeta`) is the
  complex span of the functions `g ↦ ℓ(π(g) v)` on `Bˣ`, with `v` a smooth vector of `π` and `ℓ`
  a smooth linear form on `V`.
* Module `Langlands.Automorphic.DivisionMemberGammaFactor`: `reducedNormPower absF n x w` is
  `|det(y ↦ x y)|^(w/n)`, which is `|ν(x)|^w` for the reduced norm `ν`; `reducedTraceOf n x` is
  `n⁻¹ · Tr(y ↦ x y)`, the reduced trace `τ(x)`; `simpleZetaIntegral absF n meas Φ f s` is
  `∫ Φ(x) f(x) |ν(x)|^(s − n) d meas(x)`; `simpleZetaShift n = (n − 1)/2`;
  `simpleFourier ψ n meas Φ y = ∫ Φ(x) ψ(τ(y x)) d meas(x)`.
* `IsSimpleGammaFactor q absF n ψ meas C gam` (same module) says: for every Schwartz–Bruhat
  function `Φ` on `B`, every `f ∈ C` and all rational functions `R`, `R'` such that
  `Z(Φ, s + (n − 1)/2, f)` converges absolutely on a right half-plane and equals `R(q^(-s))` on a
  right half-plane, and `Z(Φ̂, s + (n − 1)/2, f̌)` does the same with `R'`, one has
  `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))` wherever both sides are defined
  (`GammaFunctionalEquation q 1 0`). Here `Φ̂ = simpleFourier ψ n meas Φ` and
  `f̌(x) = f(Ring.inverse x)`, which is `f(x⁻¹)` on units and `f(0)` elsewhere.

For `GL_{k+1}(F)` the module uses the matrix conventions of the Library's Godement–Jacquet
theory (modules `Langlands.Representation.GodementJacquet.Zeta` and
`Langlands.Representation.GodementJacquet.AnalyticData`): `generalLinearHaar F k` is the Haar
measure of `GL_{k+1}(F)` giving `GL_{k+1}(O_F)` mass `1`; `matrixIntegral Φ s f = ∫ Φ(g) f(g) |det g|^s dg`;
`jpssShift k = k/2`; `coefficientIota f (g) = f((gᵀ)⁻¹)`; `HasShiftedRationalValue` is shifted
convergence on a right half-plane together with rational continuation; `MatrixFourierPair ψ ν Φ Φ̂`
says `Φ̂(X) = ∫ Φ(Y) ψ(Σᵢⱼ Yᵢⱼ Xᵢⱼ) d(ν^{⊗(k+1)²})(Y)`; and
`Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν σ` asserts polynomials `P`, `P^∨`, a unit
`c` and an integer `m` such that the matrix zeta integrals of `σ` converge, continue
rationally, have normalized generators `P`, `P^∨`, and satisfy
`P^∨(q^(-(1−s))) R^∨(q^(-(1−s))) = c q^(-ms) P(q^(-s)) R(q^(-s))`, wherever the denominators of
`R` at `q^(-s)` and of `R^∨` at `q^(-(1−s))` do not vanish, for every test function `Φ`, a Fourier
transform `Φ̂` of it, every coefficient `f` and every pair of continuations `R` of
`Z(Φ, s + k/2, f)` and `R^∨` of `Z(Φ̂, s + k/2, coefficientIota f)`.

## The statement

`SplitSimpleAlgebraGammaExistsStatement` is the following proposition. Let `p` be a prime,
`F : PadicField p` with `TF : F.TopologicalData`, and `n : ℕ`. Let `B : Type` be a
finite-dimensional `F`-algebra with `Algebra.IsCentral F B`, `IsSimpleRing B`,
`Module.finrank F B = n ^ 2` and an `F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`, with the topology
and σ-algebra above. Let `ψ` be a unitary additive character of `F` different from `1`, and
`π : Representation ℂ Bˣ V` with `Langlands.IsAdmissible π` and `π.IsIrreducible`. Let `C` be
the set of functions `f : B → ℂ` with `f x = 0` for every non-unit `x` and with `u ↦ f u` in
`biSmoothMatrixCoefficients π`. Then there are `gam : RatFunc ℂ` with `gam ≠ 0` and an additive
Haar measure `meas` on `B` with

`IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas C gam`.

## Declarations

| Declaration | Kind | Content |
| --- | --- | --- |
| `SplitSimpleAlgebraGammaExistsStatement` | proposition | the statement above |
| `splitSimpleAlgebraGammaExists` | theorem | the proposition holds |
| `SplitGamma.gammaExists` | theorem | the same theorem, proved inside the auxiliary section |
| `SplitGamma.det_mulLeft_matrix` | theorem | `det(Y ↦ A Y) = (det A)^n` on `M_n(K)` |
| `SplitGamma.trace_mulLeft_matrix` | theorem | `Tr(Y ↦ A Y) = n · tr A` on `M_n(K)` |
| `SplitGamma.det_mulLeft_algEquiv`, `SplitGamma.trace_mulLeft_algEquiv` | theorems | an algebra isomorphism preserves determinant and trace of left multiplication |
| `SplitGamma.trace_mul_eq_rectangularPairing` | theorem | `tr(Y X) = Σᵢⱼ Xᵢⱼ (Yᵀ)ᵢⱼ` |
| `SplitGamma.splitHomeomorph`, `SplitGamma.splitMeasurableEquiv` | definitions | `e : B ≃ₐ[F] M_n(F)` as a homeomorphism and a measurable equivalence |
| `SplitGamma.splitUnitsEquiv` | definition | the isomorphism of topological groups `GL_n(F) ≃ Bˣ`, `g ↦ e⁻¹ g` |
| `SplitGamma.det_mulLeft_symm`, `SplitGamma.reducedNormPower_symm`, `SplitGamma.reducedTraceOf_symm`, `SplitGamma.isUnit_symm_iff` | theorems | reduced norm, reduced trace and units of `B` in terms of matrices |
| `SplitGamma.IsDensityConstant` | definition | `c` is the constant relating the product measure on `M_{k+1}(F)` to the Haar measure of `GL_{k+1}(F)` (step 2 below) |
| `SplitGamma.splitMeasure` | definition | the image under `e⁻¹` of the product measure `ν^{⊗(k+1)²}` |
| `SplitGamma.integral_splitMeasure`, `SplitGamma.splitMeasure_isAddHaarMeasure` | theorems | change of variables; `splitMeasure` is an additive Haar measure |
| `SplitGamma.density_cpow` | theorem | the same relation with the power `w − (k+1)` of the absolute value of the determinant on matrices and `w` on the group |
| `SplitGamma.simpleZetaShift_eq_jpssShift` | theorem | `simpleZetaShift (k + 1) = jpssShift k` |
| `SplitGamma.simpleZetaIntegral_split` | theorem | zeta integral on `B` = `c` × matrix zeta integral |
| `SplitGamma.simpleFourier_split` | theorem | Fourier transform on `B` = matrix Fourier transform at the transpose |
| `SplitGamma.ringInverse_symm_transpose` | theorem | `(e⁻¹(gᵀ))⁻¹ = e⁻¹((g⁻¹)ᵀ)` |
| `SplitGamma.dualZetaIntegral_split` | theorem | dual zeta integral on `B` = `c` × matrix zeta integral against `coefficientIota` |
| `SplitGamma.hasNormalizedMatrixFunctionalEquationData_of_isAdmissible` | theorem | every irreducible admissible representation of `GL_{k+1}(F)` has normalized matrix functional-equation data |

## The proof

Fix `p`, `F`, `TF`, `n`, `B`, an isomorphism `e : B ≃ₐ[F] M_n(F)`, `ψ` and `π`.

1. **Normalization.** `PadicField.TopologicalData.eq_canonicalTopologicalData` identifies `TF`
   with `F.canonicalTopologicalData`, so the topology, `q` and `|·|` are the canonical ones used
   by the matrix theory. `n ≠ 0`, since otherwise `B ≅ M_0(F)` would be the zero ring, which a
   simple ring is not; write `n = k + 1`.
2. **Measures.** `HarmonicAnalysis.padicSelfDualMeasureExists` gives an additive Haar measure `ν`
   on `F` self-dual for `ψ`. The witness measure on `B` is `splitMeasure`, the image of the
   product measure `rectangularMeasure ν (k+1) (k+1)` on `M_{k+1}(F)` under `e⁻¹`. It is an
   additive Haar measure because `e⁻¹` is an additive homeomorphism
   (`AddEquiv.isAddHaarMeasure_map`). `Padic.exists_integral_regularMatrix_density` gives
   `c > 0` with `∫ f dX = c ∫ f(g) |det g|^(k+1) dg` (with `dg = generalLinearHaar F k`) for
   every `f` vanishing off the invertible matrices.
3. **The representation of `GL_{k+1}(F)`.** `σ = π ∘ splitUnitsEquiv` is admissible
   (`isAdmissible_comp_continuousMulEquiv`) and irreducible
   (`isIrreducible_comp_continuousMulEquiv_iff`). For `f ∈ C`, the function
   `f'(g) = f(e⁻¹ g)` lies in `biSmoothMatrixCoefficients σ`
   (`map_biSmoothMatrixCoefficients_le`).
4. **Data for `σ`.** `hasNormalizedMatrixFunctionalEquationData_of_isAdmissible` gives
   `P`, `P^∨`, `c₀`, `m` with `NormalizedMatrixFunctionalEquationData`. Its proof follows the
   proof of `genericMatrixFunctionalEquationReduction` (module
   `Langlands.Representation.GodementJacquet.GenericMatrixFunctionalEquationReductionProof`),
   using admissibility and irreducibility only, and restates that module's three private
   auxiliary lemmas: `σ` embeds into a normalized product induced from irreducible supercuspidal
   representations (`Classification.irreducible_supercuspidalProduct_embedding`); each block has
   a central quasicharacter on the scalars (`admissibleSchur_centralCharacter`) and data by
   `tateMatrixFunctionalEquation` (rank `1`) or `supercuspidalMatrixFunctionalEquation`
   (rank `≥ 2`); the product has data by `finiteProductMatrixFunctionalEquation`; and `σ`
   inherits them as a subrepresentation of a smooth representation
   (`Padic.normalizedMatrixFunctionalEquationData_of_subquotient`).
5. **The gamma factor.** `gam = rationalGammaExpression δ c₀ m P P^∨` with `δ = q⁻¹`, that is
   `gam(X) = c₀ X^m P(X) / P^∨(q⁻¹/X)`. It is nonzero since `P ≠ 0` and `P^∨ ≠ 0`
   (`IsNormalizedGenerator.polynomial_ne_zero`) and the substitution `X ↦ q⁻¹/X` is injective.
6. **Algebra.** The determinant of `y ↦ x y` on `B` is `det(e x)^(k+1)` and its trace is
   `(k+1) · tr(e x)` (`det_mulLeft_matrix`, `trace_mulLeft_matrix`, transported by
   `det_mulLeft_algEquiv`, `trace_mulLeft_algEquiv`). Hence `|ν(e⁻¹ X)|^w = |det X|^w` for
   invertible `X` (`reducedNormPower_symm`) and `τ(e⁻¹ X) = tr X` (`reducedTraceOf_symm`;
   `k + 1 ≠ 0` in `F` because `F` has characteristic `0`).
7. **Zeta integrals.** Let `Φ` be a Schwartz–Bruhat function on `B`, `f ∈ C`, and `R`, `R'` as
   in `IsSimpleGammaFactor`. Put `Φ' = Φ ∘ e⁻¹` (`Hecke.TestFunction.pullback`), a test function
   on `M_{k+1}(F)`, and let `Φ̂'` be its Fourier transform from the data. Then:
   * `Z_B(Φ, s + k/2, f) = c · Z(Φ', s + k/2, f')` (`simpleZetaIntegral_split` with
     `density_cpow`, using `simpleZetaShift (k+1) = jpssShift k`);
   * `simpleFourier ψ (k+1) meas Φ (x) = Φ̂'((e x)ᵀ)` (`simpleFourier_split`, since
     `τ(x · e⁻¹X) = tr((e x) X) = Σᵢⱼ Xᵢⱼ ((e x)ᵀ)ᵢⱼ`);
   * `Z_B(Φ̂, s + k/2, f̌) = c · Z(Φ̂', s + k/2, coefficientIota f')` (`dualZetaIntegral_split`:
     substitute `X ↦ Xᵀ`, which preserves the product measure
     (`measurePreserving_transpose_rectangularMeasure`), apply the density, and use
     `(e⁻¹(gᵀ))⁻¹ = e⁻¹((g⁻¹)ᵀ)`).
8. **Continuations.** Convergence of the matrix integrals on a right half-plane comes from the
   data (`MatrixConvergesOnRight`, `IotaMatrixConvergesOnRight`). By step 7 the matrix integrals
   continue to `c⁻¹ R` and `c⁻¹ R'` (`hasRationalContinuation_const_mul`). The functional
   equation of the data for this pair gives, through
   `NormalizedFunctionalEquation.rational_gamma_identity`, the identity of rational functions
   `R'(q⁻¹/X) c⁻¹ = gam · c⁻¹ R`; cancelling `c⁻¹` (a constant, fixed by the substitution)
   gives `R'(q⁻¹/X) = gam · R`, and
   `RationalGammaComparison.gammaFunctionalEquation_of_rational_identity` turns this into
   `GammaFunctionalEquation q 1 0 gam R R'`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §3, printed p. 29: the setting, the reduced trace, the Fourier transform (3.1) and
  coefficients. Theorem 3.3, printed pp. 30–31, parts (1), (2) and (4), of which the proposition
  is the case `B = M_n(F)`, that is `m = n` and `D = F`.
* The proof uses the Library's matrix form of the Godement–Jacquet theory for `GL_n(F)`, whose
  modules give their own sources, rather than the argument of Godement–Jacquet §3. The
  reduction in step 4 is the one of
  `Langlands.Representation.GodementJacquet.GenericMatrixFunctionalEquationReductionProof`.
