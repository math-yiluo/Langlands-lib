# Factorization of diagonal-vanishing maps through the Jacobian

`Langlands.AbelianScheme.curveJacobianFactorization` proves
`CurveJacobianFactorizationStatement.{u}`. For the Jacobian pair `(J, F)` of
a smooth proper geometrically connected curve `C` over `k`, a morphism
`φ : C ×_k C ⟶ B` over `k` that vanishes on the diagonal has a factorization
`F ≫ hom f = φ` for a homomorphism `f : J ⟶ B`. This is the existence
assertion of J. S. Milne, *Jacobian varieties*
(`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 and
Remark 6.5 (PDF pp. 20–21), with all genera covered.
[Statement](CurveJacobianFactorizationStatement.md)

The Lean term applies `curveJacobianFactorizationReduction` to
`curveHilbertDifferenceSum`, `curveHilbertLinearEquivalence`, and
`curveAbelDifferenceQuotientStatement`.
[Reduction](CurveJacobianFactorizationReduction.md)

Write `d₀` for the quotient theorem's threshold, which its proof takes to
be the arithmetic genus, and set `d = d₀ + 1`. The difference sum theorem
gives maps `Ψ_d` and `Ψ_2d` from the squares of the respective Hilbert
schemes to `B`. On a pair of split divisors their value is the sum of
`φ(xᵢ, yᵢ)` for the two tuples of points. If `(D, E)` and `(D', E')` have
equal Abel difference over an algebraically closed field, then `D + E'`
and `D' + E` are linearly equivalent. The linear-equivalence theorem
compares `Ψ_2d` at those first divisors with common second divisor `E + E'`.
Order the summands of the second divisor as `E, E'` and `E', E`,
respectively. The extra summands of `φ` are diagonal values, so this
comparison gives `Ψ_d(D, E) = Ψ_d(D', E')`.
[Difference sums](CurveHilbertDifferenceSumProof.md)
[Constancy on linear systems](CurveHilbertLinearEquivalenceProof.md)

The quotient theorem descends `Ψ_d` to a morphism `f : J.X ⟶ B.X` over `k`.
Its proof projects the scheme-theoretic image of the Abel difference map
paired with `Ψ_d` onto `J`. The projection is an isomorphism by properness,
geometric fibre constancy, lifting over separably closed fields, and
normality of `J`. This gives the formula for `f` on the classes of split
divisor differences over every test scheme.
[Abel difference quotient](CurveAbelDifferenceQuotientProof.md)

The reduction evaluates that formula over `C` on the identical divisors
`d[Δ]`, where `Δ` is the graph of `𝟙 C`. The class is trivial and every
summand of `φ` vanishes. Dominance of `C ⟶ Spec k` and separatedness of
`B` show that `f` preserves the unit, so field rigidity makes it a
homomorphism. Over `C ×_k C`, evaluating on
`([P₁] + d₀[P₂], (d₀ + 1)[P₂])` gives the class `[P₁] - [P₂]` classified by
`F` and the value `φ(P₁, P₂)`. This is the required equality of morphisms.
[Pointed rigidity](FieldPointedMorphismRigidityProof.md)
