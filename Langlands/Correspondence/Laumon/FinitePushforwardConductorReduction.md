# Reduction of the finite-pushforward conductor formulas

Module `Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`.

## Statement

`Langlands.Henniart.Laumon.FinitePushforwardConductorReductionStatement`:

`LocalTermsStatement → FinitePushforwardSwanStatement → FinitePushforwardRiemannHurwitzStatement → FinitePushforwardConductorStatement`.

The theorem `Langlands.Henniart.Laumon.finitePushforwardConductorReduction` proves it.

`Langlands.Henniart.Laumon.FinitePushforwardConductorStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`) concerns a finite morphism `f : Y → X` of smooth
integral curves over a finite field `k`, with separable extension of function fields of degree
`n`, and a constructible complex `K` on `Y`. It states the generic rank formula
`r(f_*K) = n r(K)`, and, at every closed point `x` of `X` with sums over the closed points `y`
above `x`, the degree-weighted stalk rank, Swan and total conductor formulas. It also states
`χ_c(X_k̄, f_*K) = χ_c(Y_k̄, K)` and, for proper `X`, the Riemann–Hurwitz formula with constant
coefficients. The two input statements defined here are clauses of it, stated separately with the
same hypotheses and the same Lean expressions:

* `FinitePushforwardSwanStatement`: for every `K` and closed point `x`,
  `deg x · s_x(f_*K) = Σ_y deg y · (s_y(K) + (δ_y + 1 - e_y) r(K))`, where `s` is
  `localSwanTerm`, `δ_y` is `curveDifferentExponent` and `e_y` is
  `AlgebraicGeometry.Scheme.Hom.ramificationIndex`;
* `FinitePushforwardRiemannHurwitzStatement`: if `X` is proper, `δ_y` vanishes at all but
  finitely many closed points `y` and `χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg y · δ_y`.

The third input, `LocalTermsStatement` (module `Langlands.Correspondence.Laumon.EulerPoincare`),
says among other things that every cohomology sheaf of a constructible complex on a smooth curve
is lisse on a nonempty open, and that on an open where all of them are lisse `r_z(K) = r(K)`.

## Source

The clauses of the target follow Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et
cohomologie des variétés abéliennes*, Séminaire Bourbaki 286, §4, proof of Lemme 1 (printed
p. 134). For a finite morphism `f : C' → C` of curves with function fields `K' ⊃ K` and
`A = f_*A'`, Raynaud notes `cl_R(A_η̄) = [K' : K] cl_R(A'_η̄')` for the generic stalks. He also
notes `H^i_x(A) ≅ Σ_{x' ↦ x} H^i_{x'}(A')` and the formula of Hurwitz
`χ(C') = [K' : K] χ(C) + d(K' : K)`. The Library statement
`CurveRiemannHurwitzDifferentStatement` records that this formula needs a minus sign before
`d(K' : K)` under the convention `χ = 2 - 2g`; the Riemann–Hurwitz input above has the minus sign.

The generic rank is proved here by a different route from Raynaud's generic stalk computation.
It specializes the degree-weighted stalk rank formula to a closed point over which all the data
are unramified and lisse, then applies the fundamental identity `Σ e_y f_y = n` (Serre, *Local
Fields*, I §4, Prop. 10).

## Further results of the module

* `Scheme.Hom.eq_genericPoint_of_apply_eq`: for a finite morphism `f : Y ⟶ X` of integral
  schemes, a point `y` with `f y = η_X` is the generic point of `Y`.
* `exists_finitePoints_mem`: a nonempty open of a scheme locally of finite type over a finite
  field contains a point with finite residue field.
* `exists_opens_forall_isAdicLisseSheaf`: assuming `LocalTermsStatement`, for a constructible
  complex `K` on a smooth integral curve over a finite field there is an open `U` containing the
  generic point on which every cohomology sheaf `𝓗^i K` is lisse.
* `fibreFinset f x`, `mem_fibreFinset`, `finsum_fibre_eq_sum`,
  `finsum_finitePoints_fibre_eq_sum`: the finitely many points with finite residue field above a
  point `x`, and the conversion of `finsum`s over the fibre above a point `x` with finite residue
  field (over all points of `Y`, or over those with finite residue field) into sums over this
  finset.
* `sum_fibreFinset_ramificationIndex_mul_degreeOver`: the fundamental identity
  `Σ_{y ↦ x} e_y deg y = n deg x` (`Langlands.AlgebraicGeometry.curveFundamentalIdentity`) as a sum
  over `fibreFinset f x`.
* `genericRank_lowerShriek`: assuming `LocalTermsStatement`, `r(f_!K) = n r(K)`, where `f_!` is
  `boundedConstructibleLowerShriek`.
* `degreeOver_mul_totalConductor_lowerShriek`: if `r(f_!K) = n r(K)` and the Swan formula holds
  at `x`, then `deg x · a_x(f_!K) = Σ_y deg y · (a_y(K) + δ_y r(K))`, where `a` is
  `totalConductor`.

## Proof

*Generic rank.* Let `L = f_!K`. By `exists_opens_forall_isAdicLisseSheaf` there are opens
`U_X ∋ η_X` and `U_Y ∋ η_Y` on which all cohomology sheaves of `L`, respectively of `K`, are
lisse. The common lisse open is the intersection of the lisse opens of `LocalTermsStatement` for
the finitely many degrees in which `K` has nonzero cohomology (`ProEtale.mem_boundedConstructible_iff`).
It is lisse in the remaining degrees because the zero sheaf is lisse (`IsAdicLisseSheaf.of_isZero`);
restriction to a smaller open uses `IsAdicLisseSheaf.upperStar_of_comp`.
`Langlands.AlgebraicGeometry.Scheme.Hom.exists_opens_ramificationIndex_eq_one` gives an open
`V ∋ η_X` over which `e_y = 1` at every closed point. The image under `f` of the closed set
`Y ∖ U_Y` is closed (`f` is a closed map) and does not contain `η_X`
(`Scheme.Hom.eq_genericPoint_of_apply_eq`). So `U_X ∩ V ∩ (X ∖ f(Y ∖ U_Y))` is a nonempty open,
and it contains a closed point `x` (`exists_finitePoints_mem`, using that `X` is a Jacobson space
and `Scheme.Hom.finitePoints_eq_closedPoints`). At `x`, `LocalTermsStatement` gives
`r_x(L) = r(L)` and `r_y(K) = r(K)` for every `y` above `x`. So the stalk rank formula
`degreeOver_mul_stalkRank_lowerShriek` becomes `deg x · r(L) = (Σ_y deg y) · r(K)`. Since every
`e_y = 1`, the fundamental identity gives `Σ_y deg y = n deg x`, and `deg x ≠ 0` gives
`r(L) = n r(K)`.

*Total conductor.* With `a_z = r + s_z - r_z`, all sums over the fibre become sums over
`fibreFinset f x`. The identity reduces termwise to the Swan formula, the stalk rank formula, the
generic rank formula and the fundamental identity `Σ_y e_y deg y = n deg x`: the terms
`deg y · (1 - e_y) r(K)` of the Swan formula and `deg y · r(K)` of the target combine to
`n deg x · r(K) - Σ_y e_y deg y · r(K) = 0`.

*Reduction.* The generic rank and total conductor clauses are the two theorems above. The stalk
rank clause is `degreeOver_mul_stalkRank_lowerShriek` and the Euler characteristic clause is
`compactEulerCharacteristic_lowerShriek` (module
`Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks`; a finite morphism is separated,
quasi-compact, locally quasi-finite and locally of finite type). The Swan and Riemann–Hurwitz
clauses are the two input statements.

## Sources

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes (d'après Ogg–Šafarevič et Grothendieck)*, Séminaire Bourbaki 286 (1964/65),
  Séminaire Bourbaki 9 (1966), 129–147, `raynaud-1965-bourbaki-286-euler-poincare`, §4, proof of
  Lemme 1, printed p. 134. SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`.
- Jean-Pierre Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979,
  `serre-1979-local-fields`, Chapter I, §4, Proposition 10, printed pp. 14–15. SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.

## Axioms

`#print axioms` for `finitePushforwardConductorReduction`, checked in the pinned environment,
lists only `propext`, `Classical.choice` and `Quot.sound`.
