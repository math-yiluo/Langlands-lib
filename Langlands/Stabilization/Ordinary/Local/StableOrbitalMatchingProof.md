# Proof of the stable projection and its action on germs

`Langlands.Stabilization.Ordinary.Local.stableOrbitalMatching` proves
`Langlands.Stabilization.Ordinary.Local.StableOrbitalMatchingStatement`
(module `Langlands.Stabilization.Ordinary.Local.StableOrbitalMatching`).
The proof uses the finite sets of representatives in `LocalTestData`, the
descent of matchings to quotients in
`Langlands.Endoscopy.SimultaneousTransfer.TransferDescent`, and the
local duality lemmas of `Langlands.Endoscopy.Weighted.OrbitalGermProof`.

## The Lean proof

1. `stableRows_row` computes the row of `stableRows` at a target index
   \((i,x)\). The linear combination of the normalized orbital integrals
   with the coefficients \(w_i(x)/w_i(y)\) is a sum over the
   representatives \(y\in R_{i,x}\). Each normalized integral is
   \(w_i(y)\,O_i(y,\cdot)\), and the weight \(w_i(y)\) is positive
   (`LocalTestData.weight_pos`), so it cancels against the denominator.
   The sum becomes \(w_i(x)\sum_{y}O_i(y,\cdot)\), which is the orbital
   evaluation of `Measures.stableTests` at \((i,x)\).
2. `stableRows_support` takes an index \(z\) with a nonzero coefficient in
   the row at \(k\). The coefficient is a finite sum of single
   coefficients, so one summand is nonzero, and \(z=(i,y)\) for a
   representative \(y\in R_{i,x}\). Each representative is geometrically
   conjugate to \(x\) (the field `stable` of `Representatives`), so the
   hypothesis on the invariant gives \(p(z)=p(k)\).
3. The regular locus of `stableRows` is the full target index set.
   Hence a test whose target evaluations all vanish lies in the joint
   kernel, which is determination, and detection at any filter holds
   directly. By the first step each test function matches itself.
   `transferDescent` gives the unique transfer \(T\).
   `Matching.Determines.eq_of_eval_eq`, together with the row
   calculation, identifies \(T[f]_A\) with \([f]_B\). Every class of
   \(B\) is the class of a test function, so \(T\) is surjective.
4. Let \(L\) be the pullback of a filter \(E\) under \(p\). A set in \(L\)
   contains a preimage \(p^{-1}(W)\) with \(W\in E\). If a target index
   lies in \(p^{-1}(W)\), so does the support of its row, by the second
   step. This is `RowsNear m L L`. `RowsNear.transfer_vanishing` then maps
   the vanishing space of \(A\) at \(L\) into that of \(B\), and
   transposition gives
   \(T^*(\operatorname{geometricAt}(B,L))\subseteq\operatorname{geometricAt}(A,L)\)
   without a finite dimension assumption. When the local test quotient
   of \(A\) is finite dimensional, `transferGerm` gives a set \(U\in L\)
   on which \(gT^*=T^*h\) holds on `regularSpan B (U ∩ m.regular)`. Since
   the regular locus is everything, this is `regularSpan B U`.

## Scope

The proof uses only the definitions of the two orbital families, the
positivity of the discriminant weights and the linear algebra of
matchings and local duals. It uses no weighted stabilization, no trace
formula and no induction hypothesis of the stabilization.
