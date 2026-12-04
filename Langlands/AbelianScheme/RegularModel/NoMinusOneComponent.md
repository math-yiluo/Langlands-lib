# Minimal regular models have no numerical exceptional components

The theorem `Langlands.AbelianScheme.minimalRegularModelNoMinusOneComponent`
proves `MinimalRegularModelNoMinusOneComponentStatement` in every universe. Let
`X` be a relatively minimal regular proper model over a discrete valuation ring
`R` of a smooth proper geometrically connected curve. Let `E` be an integral
curve in the special fibre with a closed immersion `j : E → X` of invertible
kernel and arithmetic genus zero over the residue field `k`. The genus
hypothesis `E.arithmeticGenus k = 0` means `dim_k H¹(E, 𝒪_E) = 0`. This is
the Lean convention, and it applies even when the field of constants
`Γ(E, 𝒪_E)` is larger than `k`. Stacks defines the genus only when
`H⁰(E, 𝒪_E) = k`; see *Algebraic Curves*, Section 53.8
([tag 0BY6](https://stacks.math.columbia.edu/tag/0BY6)). Then the normal
degree `deg_k j^*(I_E^∨)` is not `-[Γ(E, 𝒪_E) : k]`.

The proof assumes the equality and constructs a contraction of `E`, which
relative minimality forbids.

1. The structure morphism `p : E → Spec k` is proper, because `j` followed by
   the proper model is proper and `Spec k → Spec R` is separated.
   `exists_projectiveLine_conormal_of_numerical` gives a finite extension `κ`
   of `k`. Over `κ`, `E` is the projective line, has `H⁰(𝒪) = κ` and genus
   zero, and its normal bundle has degree `-1`.
2. The closed immersion `j` factors through the isomorphism `E ≅ V(ker j)`.
   The transport lemmas of `SteinChartRegularity` move the curve data over `κ`
   to `V(ker j)`. The normal degree is unchanged under the pullback
   comparison. Points of `E` lie over the closed point because the residue
   field has a single prime.
3. The model is integral (`isIntegral_of_regularProperCurveModel`). Its
   generic point lies in the image of the generic curve, which lies over the
   generic point of `Spec R`. `exists_veryAmple_regularProperCurveModel`
   supplies a very ample module. The curve has more than one point because its
   dimension is one.
4. `nonempty_verticalCurveContraction_of_firstKind` gives a regular proper
   contraction of `V(ker j)`. `VerticalCurveContraction.false_of_isMinimalRegularModel`
   shows that such a contraction contradicts relative minimality.

This is the argument of Stacks Project, *Semistable Reduction*, Lemma 11.5
(tag 0CA6, p. 42) combined with Lemma 8.5 (tag 0CD9, pp. 34–35): a component of
genus zero with self-intersection `-[κ : k]` is an exceptional curve of the
first kind, and it can be contracted (*Resolution of Surfaces*, Lemma 16.8, tag
0C2M).
