# Proof of the height family statement

The module `Langlands.Stabilization.Local.WeightedReal.HeightFamilyProof`
proves `HeightFamilyStatement` of the module `HeightFamily` as the theorem
`heightFamilyZeroValue`.

The mathematical source is Arthur, *An introduction to the trace formula*
(Clay Math. Proc. 4, 2005), §17, p. 99, and §18, p. 102. The points
\(-H_P(x)\) form a positive \((G,M)\)-orthogonal set. The functions
\(e^{-\lambda(H_P(x))}\) are then a \((G,M)\)-family, whose value at zero is
the volume of the convex hull of these points in \(\mathfrak a_M^G\). For
\(L\supseteq M\) the induced \((G,L)\)-family is the exponential family of
the projections \(H_P(x)_L=H_Q(x)\). The Lean proof follows this route and
takes the volume formula from `weightHull` (module `WeightHullProof`).

## Generic lemmas on chamber heights

Let `R` be a root set in the Euclidean space `E`, `b` a subspace, and
`K : parabolics R b → relativeSpace R b` heights on the chambers of `b`.

- `chamberExtension K : Finset E → b` includes `K S` in `b` on the chambers
  and is `0` elsewhere. `chamberExtension_coe` gives its value on a chamber.
- `orthogonal_chamberExtension`: suppose that `K T - K S = r • v` with
  `r ≥ 0` whenever the chambers `S` and `T` of `b` are adjacent along `v`
  (`IsAdjacentAlong`: `v` is a simple root of `S` and `-v` one of `T`, and
  every root of `R` whose restriction to `b` is not a real multiple of `v`
  lies in `S` exactly when it lies in `T`). This
  is the form of the field `positive` of `RealParabolicHeights`. Then
  `-chamberExtension K` is an `IsPositiveOrthogonalSet` and
  `chamberExtension K` is an `IsOrthogonalHeights`.
- `twistedWeight_chamberExtension`: for a root set and a Levi space `b`,
  under the same hypothesis, `twistedWeight R b (chamberExtension K)` equals
  `arthurWeight volume (fun S => -K S)`. The proof applies `weightHull` to the
  positive orthogonal set. It then replaces the ambient measurable structure
  of `E` by `borel E` (`BorelSpace.measurable_eq` and `subst`), the structure
  that `projectedWeight` uses. Finally the orthogonal projection onto
  `relativeSpace R b` fixes the points `-K S`, which already lie in that
  space.
- `inducedFamily_heightFamily_eq`: let `b ≤ a`, and let `H : Finset E → a` be
  heights whose exponential family is a `(G, M)`-family. Suppose
  `K Q = b.starProjection (H S)` for all chambers `Q ⊆ S`. Then on every
  chamber `Q` of `b`, `inducedFamily R b a (heightFamily a H)` agrees with
  `heightFamily b (chamberExtension K)`. The proof picks a chamber `S ⊇ Q` of
  `a` (`exists_fine_parabolic_extension`), evaluates the induced family there
  (`inducedFamily_eq_of_extension`), and unfolds `extendParam`. This turns
  \(\Lambda\circ\mathrm{pr}_b\) at `H S` into \(\Lambda\) at the projection,
  which is `K Q`.
- `familyZeroValue_inducedFamily_heightFamily`: under the same hypotheses, the
  value at zero of the induced family is `twistedWeight R b (chamberExtension K)`.
  Both are limits of `cM R b`, a sum over the chambers of `b`, where the two
  families agree term by term.

## The theorem

Fix `X : RealJData D R a` with `X.IsHeightCompatible`, and `g`. By
definition, `X.heightFamilyAt g` is
`heightFamily a (chamberExtension fun S => X.A.height S g)`.

1. **Family.** `X.A.positive g` is the hypothesis of
   `orthogonal_chamberExtension`, so `isFamily_heightFamily_of_orthogonalHeights`
   gives `IsFamily`.
2. **Weights.** Let `L : leviSpaces R a`, so `L ≤ a` (`mem_leviSpaces_iff`).
   Unfold `RealJData.weight` and split on `L.val = a`.
   - If `L.val = a`, take `K = X.A.height · g`. A chamber `Q` of `a` contained
     in a chamber `S` of `a` equals it (`parabolic_eq_of_subset`, with
     `parabolics_subset_faces`). The starred projection onto `a` fixes
     `X.A.height Q g`, which lies in `relativeSpace R a ≤ a`. The two generic
     lemmas then give the hull volume of `-X.A.height · g`.
   - If `L.val ≠ a`, take `K = (X.larger L).A.height · g`. The compatibility
     hypothesis `X.IsHeightCompatible` is exactly the hypothesis of the
     generic lemmas. `(X.larger L).A` supplies the root set, the Levi space and
     the positivity, so the two generic lemmas give the hull volume of
     `-(X.larger L).A.height · g`.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
