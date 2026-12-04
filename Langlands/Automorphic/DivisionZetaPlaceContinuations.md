# Local continuations at finite places of the division algebra

The local zeta continuations in Godement–Jacquet, *Zeta Functions of Simple
Algebras* (1972), Theorems 3.3–3.4, printed pp. 30–38, enter the comparison
of global functional equations in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984),
B.1.e, printed pp. 80–81.

## Statement

Let `A` be a central simple algebra over a number field `F`, of reduced
degree `n`, let `p` be a finite place of `F`, and let `B = F_p ⊗_F A` with
its module topology over the completion `F_p` and its Borel σ-algebra. Let
`q` be the residue cardinality of `F_p` and `|·|` its normalized absolute
value.

`DivisionZetaPlaceContinuationsStatement` is an implication with two
hypotheses about non-split local simple algebras:

- `NonsplitAbsolutelyCuspidalZetaDataStatement`: every irreducible
  admissible absolutely cuspidal representation of the units of a
  non-split central simple algebra over a finite extension of `ℚ_p` has
  zeta data (Godement–Jacquet §§4–5);
- `IdempotentInductionZetaDataStatement`: zeta data of two admissible
  representations of the corner unit groups, on which the scalars act by
  scalars, pass to the normalized induced representation
  (Godement–Jacquet Theorem 3.4).

Under these two hypotheses it asserts the following. Let `ψ` be a
nontrivial continuous unitary additive character of `F_p`
(`UnitaryAdditiveCharacter`), let `μ` be any additive Haar measure on `B`
(`IsPlaceAddHaarMeasure`), and let `π` be an irreducible admissible
complex representation of `Bˣ`. For every Schwartz–Bruhat test `φ` on `B`
and every `f ∈ simpleCoefficients π`, that is, every smooth matrix
coefficient of `π` on `Bˣ` extended by zero to the non-units of `B`,
there are rational functions `R` and `Rd` with
`HasShiftedSimpleZetaValue q |·| n μ φ f R` and
`HasShiftedSimpleZetaValue q |·| n μ φ̂ f̌ Rd`, where
`φ̂ = simpleFourier ψ n μ φ` is the Fourier transform for `ψ` and `μ`,
and `f̌(x) = f(x⁻¹)`. Here `Z(φ, s, f)` is the integral of
`φ(x) f(x) |Nrd x|^(s − n)` against `μ`, that is, against the
multiplicative Haar measure `|Nrd x|^(−n) dμ(x)` on `Bˣ`. Explicitly,
each of `Z(φ, s + (n − 1)/2, f)` and `Z(φ̂, s + (n − 1)/2, f̌)` converges
absolutely on some right half-plane `Re s > a` and agrees there with its
rational function evaluated at `q^(−s)`.

Without the restriction to coefficients of an irreducible admissible
representation and to Schwartz–Bruhat tests the conclusion fails; this is
the scope of Godement–Jacquet Theorem 3.3(1)–(2), printed pp. 30–31.

## Proof

The proof uses preservation of the central simple structure and the
degree under scalar extension to the completion. If `B` is isomorphic to
the matrix algebra `M_n(F_p)`, `splitSimpleAlgebraZetaContinuations`
supplies one additive Haar measure for which both continuations exist,
from the analytic data of the corresponding matrix model. Otherwise the
proof applies `Reduction.zetaData_of_premises` with the absolutely
cuspidal data and the induction theorem as hypotheses and
`idempotentParabolicSubrepresentation` as the third premise, and keeps
the two continuations of the returned zeta data. In both cases
`exists_shiftedSimpleZetaValues_of_addHaar` transports the continuations
for the same test and coefficient to the prescribed measure `μ`, with the
dual test formed using `μ`: if `μ = a ν` with `a > 0`, the direct
continuation is multiplied by `a` and the dual one by `a²`.
