# Covers of the projective line with ramification index one have degree one

The module `Langlands.Correspondence.Laumon.ProjectiveCoverDegreeOne` proves
`finrank_eq_one_of_forall_ramificationIndex_eq_one`: a finite generically separable
morphism `f : Y ⟶ ℙ¹` over an algebraically closed field `κ`, from a smooth proper geometrically
connected integral curve `Y`, with ramification index `1` at every closed point, has
`[κ(Y) : κ(ℙ¹)] = 1`.

Proof. The Riemann–Hurwitz formula is the theorem `curveRiemannHurwitzDifferent` of
`Langlands.Correspondence.Laumon.CurveRiemannHurwitzProof`, a proof of
`CurveRiemannHurwitzDifferentStatement`. All ramification indices are invertible in `κ`, so the
third part of that statement (the tame form) applies and its sum vanishes: `2 g(Y) - 2 = n (2 g(ℙ¹) - 2)` with `n = [κ(Y) : κ(ℙ¹)]`. The projective line has genus
`0` (`ProjectiveSpace.isConnectedCurve_smooth_proper_genus_zero`), so `2 g(Y) - 2 = -2 n`; since
`g(Y) ≥ 0` and `n ≥ 1`, `n = 1`.
