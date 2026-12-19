# Proof: cycle matching for composite twisted endoscopic data with tempered parameters

Module `Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchProof`. It proves
`compositeTemperedCycleMatch :
CompositeTemperedCycleMatchStatement.{u, v, w, i, g, r, o, a, a₀, e, l, b, c, d, k, t}`, the
proposition of `Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchStatement`.

## The proof

The proof composes the three premises of the statement; it uses no further results.

1. **Middle identity.** The product identity of `Q₀` provides finitely many local factors
   `P j` whose twisted and stable forms agree, each with a test `x j` of nonzero stable value.
   For a matching pair, the product identity at the tests `x j` reads
   `Q₀.extendedTheta f * ∏ j, (P j).twisted (x j) = Q₀.value hp hm * ∏ j, (P j).stable (x j)`.
   The two products are equal and nonzero, so `mul_right_cancel₀` gives `Q₀.Identity`.
2. **Middle extension.** `CompositeBlockStatement` applied to `Q₀`, `Q₀.Identity`, the degree
   `d none`, the measure `ν none`, the chart `α₀`, the representation `ρ none` with `eρ`, and
   the Whittaker data `(I, q, N₀, χ₀, Ω, T)` gives an extension `A₀` of `ρ none` with
   `A₀ (q y) = q (T.op y)`, fixing every `(N₀, χ₀)`-Whittaker functional, and such that
   `CompositeMatch Q₀ α₀ b z` implies that the twisted trace of `ρ none` with `A₀` at `b` is `z`.
3. **Induced extension.** The twisted induction hypothesis at `A₀` gives the extension `A` of
   `π`, Whittaker-normalized for `(N, χ)`, whose twisted trace at `f` is that of
   `FiniteTensor.external ρ` with `PiTensorProduct.map C` at `ct f`, where
   `C = Function.update (fun i => 1) none A₀`.
4. **Descent.** `CompositeTemperedBlockStatement` applied to `Q`, `Q₀`, `π`, `A`, `ρ`, `C` and
   `ct` needs `C (some j) = 1` (`Function.update_of_ne` with `Option.some_ne_none`), the middle
   exactness for `C none` (`Function.update_self` and step 2), the twisted induction identity
   of step 3, and the Levi transfer hypothesis. It gives the exactness of `CompositeMatch Q α`
   for `A`, and with the transfer hypothesis for `Q` its totality.
5. **Cycle.** `CycleExtensionStatement` applied to `μ`, `π`, `glTwist σ n hσ`, `A`, `m` and `η`
   gives the extension `A'` with the stated value on pure tensors; its last clause, applied to
   the relation `CompositeMatch Q α` with the totality and exactness of step 4, gives the
   totality and exactness of `CycleMatch μ m (CompositeMatch Q α)`.

The witnesses of the conclusion are `Q₀.Identity` from step 1, `A` with its Whittaker property
from step 3, the totality and exactness from step 4, and `A'` with the properties from step 5.

## Checking

The module compiles with no warnings; `compositeTemperedCycleMatch` depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
