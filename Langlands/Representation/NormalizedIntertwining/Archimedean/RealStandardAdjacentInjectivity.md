# Injectivity of real adjacent standard-model exchanges

`HasInjectiveNormalizedValue` means that the normalized family admits a regular value with zero kernel. The value in the existential quantifier is a map of the induced Harish-Chandra modules.

`AdjacentIntegral.exists_injective_normalizedValue_of_pair` lifts injectivity of a regular normalized two-block value to the corresponding adjacent exchange in a real standard module. This is the induction-in-stages step for the adjacent operators in the closed-cone argument of Mœglin and Waldspurger (1989), §I.1 (2). The proof uses the compact slice formula in `RealStandardAdjacentHolomorphy`.

If two vectors have the same image under the ambient normalized value, the slice formula gives equality of the pair outputs at the identity for every ambient compact point. Right translation in the pair by a compact element moves the ambient point by the embedded compact element. The slice factor is one there, and the pair map commutes with the compact action. The pair outputs therefore agree at every compact element and hence everywhere by the triangular-compact decomposition of the pair standard module. Injectivity gives equality of the slices. Evaluating them at the identity gives equality of the original vectors at all ambient compact points, and the same decomposition gives equality on the whole group.
