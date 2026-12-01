# Proof of the Jacquet descent identity for proper twisted inductions on Levi products

`Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetDescent` proves
`Langlands.BaseChange.TwistedLeviPaleyWiener.TwistedLeviJacquetDescentStatement.{u', v', z'}`
(module `Langlands.BaseChange.TwistedLeviPaleyWienerStatements`). The field universe `u'`, the
extension universe `v'` and the carrier universe `z'` are independent, and the theorem has no
added hypothesis. [Statement](TwistedLeviPaleyWienerStatements.md)

## The result

Let `F` be a characteristic-zero nonarchimedean local field and `E/F` a cyclic extension of
degree `l` with generator `σ`, acting entrywise on matrices. Let `B` be a block shape of `n` with
Levi product `M_B = ∏ᵢ GL_{Bᵢ}(E)`. Fix Haar measures `μs C` on all Levi products, and for every
proper refinement `C` of `B` a linear map `CT C` from the test functions of `M_B` to those of
`M_C` that realizes unnormalized twisted induction from `M_C` to `M_B`
(`IsLeviInductionTransfer`). Then there are linear maps `L C` from the test functions of `M_C`
to those of `M_B`, and finitely supported complex coefficients `c` on the proper refinements of
`B`, such that:

- for every irreducible twisted character `θ` of `M_B`, the pullback `θ ∘ₗ L C` lies in the span
  of the irreducible twisted characters of `M_C`;
- every element `x` of the proper twisted induction span `leviProperInducedSpan σ B (μs B)`
  satisfies `x = ∑_C c C • (x ∘ₗ (L C ∘ₗ CT C))`.

With `L C` the Jacquet lift of Rogawski (1988), Proposition 7.1, the operator
`x ↦ x ∘ₗ (L C ∘ₗ CT C)` is induction after the unnormalized Jacquet module on twisted
characters. The identity is Rogawski's form, Lemma 8.2 and Proposition 9.1, of the
Combinatorial Lemma of Bernstein–Deligne–Kazhdan (1986), §3.3 (proved in their §5.5), applied
to properly induced elements.

## The proof

The theorem applies `twistedLeviJacquetDescent_of_prerequisites` (module
`Langlands.BaseChange.TwistedLeviJacquetDescentAssembly`) to two arguments.

- The relative trace realization `TwistedLeviJacquetTraceRealizationStatement.{u', v', z'}` is
  `twistedLeviJacquetTraceRealizationReduction.{u', v', z'}` (module
  `Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction`) applied to
  `twistedJacquetTraceRealization.{u', v', z'}` (module
  `Langlands.BaseChange.TwistedJacquetTraceRealizationProof`). The second theorem is
  Rogawski's Proposition 7.1 on `GL_n(E)`: one ambient test realizes a given Levi test on the
  unnormalized Jacquet modules of all irreducible admissible twisted pairs. The reduction
  passes from this single-`GL_n` form to the relative form for a pair of block shapes `C`
  refining `B` and admissible finite-length twisted pairs of `M_B`.
- The Mackey relations `TwistedLeviJacquetMackeyStatement.{u', v', z'}` are
  `twistedLeviJacquetMackey.{u', v', z'}` (module
  `Langlands.BaseChange.TwistedLeviJacquetMackeyProof`), Rogawski's Lemma 8.2 and §9. They
  state that the descent operators `x ↦ x ∘ₗ (L C ∘ₗ CT C)` preserve the proper twisted
  induction span, act triangularly on its induced pieces with nonzero diagonal scalars, and
  have products in their linear span.

From these two inputs, `twistedLeviJacquetDescent_of_prerequisites` builds the lift maps `L C`
linearly from pointwise lifts on a basis of the test functions of `M_C`. It obtains the span
condition from the finite length of relative Jacquet modules. It then writes the identity of the
proper induction span as a linear combination of the descent operators by the filtration
argument of Bernstein–Deligne–Kazhdan, §5.5, with the pieces filtered by their number of blocks.
The theorem uses all three inputs at the universe parameters `.{u', v', z'}` of the target.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
  (1988), 215–229. Literature ID `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`: Proposition 7.1 (printed
  pp. 219–221), Lemma 8.2 (printed p. 222), Proposition 9.1 (printed p. 223).
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic
  groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`: Combinatorial Lemma in
  §3.3 (printed p. 184) and its proof in §5.5 (printed p. 190).
