# Local gamma factors of the summands of `L²([G'])` from the simple-algebra theorem

Module `Langlands.Automorphic.DivisionMemberGammaExistsReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It proves that two propositions together imply
`DivisionMemberGammaExistsStatement`:

* `SimpleAlgebraGammaExistsStatement`: the existence of gamma factors over `p`-adic fields that
  follows from Godement–Jacquet's Theorem 3.3. For an irreducible admissible representation `π`
  of the units of a central simple algebra `B` over a finite extension of `ℚ_p`, there are a
  nonzero rational function `gam` and an additive Haar measure on `B` such that `gam` is a gamma
  factor (`IsSimpleGammaFactor`) for the span of the coefficients of `π`
  (`biSmoothMatrixCoefficients`), extended by `0` off the units. The functional equation is
  asserted for the pairs of shifted zeta integrals that converge absolutely on a right half-plane
  and have rational continuations there (`HasShiftedSimpleZetaValue`). The proposition does not
  assert the convergence, the continuation, or the form of the factors `L` and `ε`;
* `DivisionMemberLocalComponentStatement`: the coefficients at a finite place `w` of an
  irreducible summand `T` of `L²([G'])` restrict on `(E_w ⊗[E] A)ˣ` to elements of the span of
  the coefficients of one irreducible admissible representation of `(E_w ⊗[E] A)ˣ`.

The module does not prove the two propositions.

| Declaration | Kind | Content |
| --- | --- | --- |
| `isSimpleRing_of_forall_ne_zero_isUnit` | theorem | a nontrivial ring whose nonzero elements are units is simple |
| `exists_isMemberGammaFactor_of_coefficients` | theorem | the gamma factor at `w` from one representation `π` |
| `divisionMemberGammaExists_of_premises` | theorem | the reduction |
| `DivisionMemberGammaExistsReductionStatement` | proposition | the reduction, as a proposition |
| `divisionMemberGammaExistsReduction` | theorem | the proposition holds |

## Library notation

`G'`, `L²([G'])`, `R'`, `IsIrreducibleSubrepresentation`, `memberCoefficients`,
`placeCoefficient` and `IsMemberGammaFactor` are as on the pages of
`DivisionMemberGammaExistsStatement` and `DivisionMemberGammaFactor`. For a finite place `w`,
`E_w = FiniteCompletion E w` is the `p`-adic field `CompletionPadic.padicField w` over
`ℚ_p`, `p = CompletionPadic.residuePrime w`, with the topology of the completion
`CompletionPadic.topologicalData w` (module `Langlands.Global.CompletionPadic`).

## The theorems

* `isSimpleRing_of_forall_ne_zero_isUnit`: if `A` is a nontrivial ring in which every nonzero
  element is a unit, then `IsSimpleRing A`. A two-sided ideal `J ≠ 0` contains some `x ≠ 0`,
  hence `x⁻¹ x = 1`, so `J = A`.
* `exists_isMemberGammaFactor_of_coefficients`: assume `SimpleAlgebraGammaExistsStatement`. Let
  `E`, `r`, `A` and `hG'` be as in `DivisionMemberGammaExistsStatement` (central, of dimension
  `(r + 1)²`, every nonzero element a unit), `w` a finite place, `ψ` a unitary additive character
  of `E_w` different from `1`, and `T` a submodule of `L²([G'])`. Let `π` be an irreducible
  representation of `(E_w ⊗[E] A)ˣ`, admissible for the module topology of `E_w ⊗[E] A` over
  `E_w`, such that every `f ∈ memberCoefficients hG' w T` restricts on the units to an element of
  `biSmoothMatrixCoefficients π`. Then there is `gam ≠ 0` with
  `IsMemberGammaFactor hG' w ψ (r + 1) T gam`.
* `divisionMemberGammaExists_of_premises`: `SimpleAlgebraGammaExistsStatement` and
  `DivisionMemberLocalComponentStatement` imply `DivisionMemberGammaExistsStatement`.
* `DivisionMemberGammaExistsReductionStatement` is the proposition
  `SimpleAlgebraGammaExistsStatement → DivisionMemberLocalComponentStatement →
  DivisionMemberGammaExistsStatement`, and `divisionMemberGammaExistsReduction` proves it by
  `divisionMemberGammaExists_of_premises`.

The three theorems depend on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## The proof

**`exists_isMemberGammaFactor_of_coefficients`.**

1. `A` is nontrivial because its dimension `(r + 1)²` is positive
   (`Module.nontrivial_of_finrank_pos`), and simple by `isSimpleRing_of_forall_ne_zero_isUnit`.
2. `B = E_w ⊗[E] A` is a simple ring (`Langlands.CentralSimple.isSimpleRing_baseChange`) and a
   central `E_w`-algebra (`Langlands.CentralSimple.isCentral_baseChange`), both from module
   `Langlands.Algebra.CentralSimpleScalarExtension`, and
   `Module.finrank E_w B = Module.finrank E A = (r + 1)²` (`Module.finrank_baseChange`).
3. `SimpleAlgebraGammaExistsStatement` is applied with `p = CompletionPadic.residuePrime w`,
   `F = CompletionPadic.padicField w`, `TF = CompletionPadic.topologicalData w`, `n = r + 1`,
   the algebra `B`, the character `ψ` and the representation `π`. Here
   `TF.residueCardinality` and `TF.normalizedAbs` are the residue cardinality and the normalized
   absolute value used in `IsMemberGammaFactor`, so the statement gives `gam ≠ 0` and an additive
   Haar measure `meas` on `B` with `IsSimpleGammaFactor q_w |·|_w (r + 1) ψ meas C gam`, where
   `C` is the set of functions `f : B → ℂ` vanishing off `Bˣ` with `u ↦ f u` in
   `biSmoothMatrixCoefficients π`.
4. `memberCoefficients hG' w T ⊆ C`: a member coefficient `placeCoefficient hG' w y z` restricts
   on units to an element of `biSmoothMatrixCoefficients π` by hypothesis, and it is `0` at every
   non-unit by the definition of `placeCoefficient`. Since `IsSimpleGammaFactor` quantifies over
   the functions of its set, `gam` and `meas` give `IsMemberGammaFactor hG' w ψ (r + 1) T gam`.

**`divisionMemberGammaExists_of_premises`.** Given the data of `DivisionMemberGammaExistsStatement`,
`DivisionMemberLocalComponentStatement` gives an existential statement. The proof is a term that
eliminates it one component at a time: it unpacks `V`, the additive group structure of `V`, the
complex module structure of `V`, and `π` with its admissibility, its irreducibility and the
inclusion of the member coefficients in `biSmoothMatrixCoefficients π`. It passes `π` and these
three facts to `exists_isMemberGammaFactor_of_coefficients`, which gives the gamma factor. In
that theorem `V` is an implicit argument and its two structures are typeclass arguments; the
unpacked `V` and structures fill them.

Before this theorem, the module makes `FiniteAlgebraUnits.groupScheme` locally irreducible. A
`def … : Prop` stores the instance proofs inside its statement as auxiliary constants (for
example the `Module.Free E A` proof needed by `Module.finBasis E A`), so the group scheme in
`DivisionMemberGammaExistsStatement` and in `DivisionMemberLocalComponentStatement` is applied to
different but equal proof terms. With the group scheme opaque, unification compares its
arguments, which are equal by proof irrelevance, instead of unfolding the group scheme. The
module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction` uses the same
local attribute.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Theorem 3.3, printed pp. 30–31. Parts (1) and (2) give the absolute convergence of
  the zeta integrals on a right half-plane and their rational continuation, and parts (2) and (4)
  give the multiplier of the functional equation. `SimpleAlgebraGammaExistsStatement` states only
  the resulting existence of a gamma factor over `p`-adic fields, as described above; the page of
  that module derives it from the theorem.
* The premise `DivisionMemberLocalComponentStatement` does not come from this source. The page
  of its module gives its sources.
