# Difference sum maps on Hilbert schemes of points of a curve

`Langlands.AbelianScheme.curveHilbertDifferenceSum` proves
`Langlands.AbelianScheme.CurveHilbertDifferenceSumStatement`. For a smooth
proper geometrically connected curve `C` over a field `k`, a morphism
`φ : C ×_k C ⟶ B` over `k` to an abelian variety, and a scheme `H`
representing `Hilb^d_{C/k}`, it gives `Ψ : H ×_k H ⟶ B` with
`Ψ(Σᵢ [xᵢ], Σᵢ [yᵢ]) = ∏ᵢ φ(xᵢ, yᵢ)` on split divisors. The product
uses the abelian group law on points, written multiplicatively in Lean.
[Statement](CurveHilbertDifferenceSumStatement.md)

The proof applies `curveHilbertDifferenceSum_of_symmetricDescent` to
`curveHilbertSymmetricDescent`. The reduction uses rigidity over `k` to
establish the identity
`φ(a, b) · φ(a', b') = φ(a, b') · φ(a', b)` on points over any `k`-scheme.
This makes the product of the pairwise values invariant under separate
permutations of the two tuples. [Reduction](CurveHilbertDifferenceSumReduction.md)

The reduction uses symmetric descent first on the second tuple, with
`C^d` as parameter scheme. Uniqueness preserves invariance under
permutations of the first tuple. A second application, with `H` as
parameter scheme, gives `Ψ`. The two descent formulas evaluated on the
graph products give the required value on split divisors.
[Symmetric descent](CurveHilbertSymmetricDescentProof.md)
