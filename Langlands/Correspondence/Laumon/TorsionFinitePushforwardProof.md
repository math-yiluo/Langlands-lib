# Finite direct images and the torsion Euler–Poincaré formula

The module `Langlands.Correspondence.Laumon.TorsionFinitePushforwardProof` proves

```lean
theorem Langlands.Henniart.Laumon.torsionFinitePushforward :
    Langlands.Henniart.Laumon.TorsionFinitePushforwardStatement.{u}
```

Let `f : Y ⟶ X` be a finite morphism of proper smooth integral curves over a finite field
`k`, étale over a nonempty open `U` with nonempty preimage `V = f⁻¹(U)`. Let `Λ` be a finite
field of characteristic different from that of `k` and `G` a finite locally constant étale
sheaf of `Λ`-modules on `V`. The theorem says that `TorsionEulerPoincareFormulaHolds` for `G`
on `V ⊆ Y` if and only if it holds for `(f|_U)_* G` on `U ⊆ X`. This is the finite direct
image step of Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des
variétés abéliennes*, Séminaire Bourbaki 286 (1965), §4, Lemme 1, printed pp. 133–134.

The proof applies `torsionFinitePushforwardReduction` to four comparisons. The compactly
supported cohomology comparison `torsionCompactCohomologyFiniteLowerStar` identifies the
Euler characteristics of the two sheaves. The generic rank comparison
`torsionGenericRankFiniteLowerStar` multiplies the rank by `n = [K(Y) : K(X)]`.
`torsionOpenCurveRiemannHurwitz` expresses `n · χ_c(U, Λ) − χ_c(V, Λ)` as the sum of
`deg(y) · (δ_y + 1 − e_y)` over the closed points `y` outside `V`, where `δ_y` is the
different exponent and `e_y` is the ramification index. These cohomology terms are taken
over an algebraic closure of `k`.

For the Swan comparison, `torsionGenericModuleFiniteLowerStar` identifies the generic
Galois action of the direct image with the coinduced action. `torsionInducedCompletionSwan`
computes its cardinality Swan conductor as a sum over the points above each closed point
of the base. `torsionPointSwanFiniteLowerStarReduction` converts the cardinality conductors
to the finite-coefficient conductors by division by `log |Λ|`. The resulting difference of
the degree-weighted Swan sums is the same Riemann–Hurwitz correction multiplied by the
generic rank of `G`. In `torsionFinitePushforwardReduction` the correction cancels, giving
the same difference between the two sides of the Euler characteristic formula on `V` and
on `U`.
