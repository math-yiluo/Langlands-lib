# Two fine limits from a translated wall induction

On a connected group, `ParabolicPair.HasWallTranslation Q π` describes a
comparison on Harish-Chandra modules. Choose a real Cartan root whose inverse
Cayley transform gives a compact Cartan and a simple root \(β\) for a positive
system \(Δ\). The original Cartan has split part that of \(Q\). Let \(λ\) be
dominant, singular on \(β\), regular on the compact roots, with \(λ-ρ(Δ)\)
analytically integral. Set
\[
 μ=2ρ(Δ)-β,\qquad ν=λ+μ.
\]
The data include an irreducible discrete series \(σ\) on the zero Levi with
the wall prescription `IsWallLeviSeries` at \(ν\), including the residual sign,
and an irreducible finite-dimensional Hilbert representation \(F\) with bottom
weight \(-μ\). The comparison is the equivalence
\[
 (X_{I_Q(σ,0)}\otimes X_F)_{[χ_λ]}\simeq X_π
\]
for the **entire** generalized central block of the indicated tensor product.
Here \(X\) denotes the Harish-Chandra module. The comparison is a hypothesis.
No condition limits the singularities of \(λ\) to just one root pair.

The construction follows the translation argument for the Schmid identities
in Knapp and Zuckerman, *Classification of irreducible tempered representations
of semisimple groups*, Part I, §4, printed p. 410. The specific shift and
the following deduction use `CayleySimpleWallShift`, `CayleyOnePairRealization`,
`CayleyWallTranslation` and `TranslationAdjacentSum`.

1. `simpleWallShift_onePair` gives a parameter \(ν\) singular only at \(±β\).
   Its strict positive roots are precisely \(Δ\setminus\{β\}\). Thus the
   two unitary limits in the one-pair formula use \(Δ\) and the chamber
   obtained by reversing \(β\).
2. `IsAdjacentLimitSum.exists_fine_simpleWallShift` translates the two limits
   by the given \(F\). The bottom weight vanishes on the coroot of \(β\),
   so the same factor works for both systems. The central character at \(λ\)
   is independent of the choice between them. Regularity on compact roots
   gives nondegeneracy and fineness for each lower limit. Exactness of
   translation followed by unitary splitting gives the two-term orthogonal
   sum in any unitary admissible model of the translated block.
3. `RealCartanRootTriple.exists_fine_limits_of_translatedWallSeries` applies
   these steps under the connected-real-points hypothesis. It records the
   actual parameters of the two lower limits. `HasWallTranslation.exists_fine_limits`
   packages their sum using the two Boolean indices.
4. For imaginary induction from a unitary irreducible discrete series,
   `hasCayleyDecomposition_of_wallTranslation` obtains admissibility and
   unitarity of the lower induction. `hasCayleyDecomposition_of_fineLimits`
   then realizes the two fine limits by full-Levi induction with the required
   singular coroot data.
