# Nested rational parabolics: proof

This module proves `NestedParabolicStatement` from
`Langlands.Endoscopy.Weighted.LeadingFaceProjection` as the theorem
`Langlands.Endoscopy.Weighted.Facet.nestedParabolicViaDynamics`. Let `J₁ : Y.Parabolic T₁ q₁` and
`J₂ : Y.Parabolic T₂ q₂` be rational parabolics of the same inherited data `Y`, with parabolics
\(Q_1, Q_2\) of \(G = \)`Y.C.G` and Levis \(L_1, L_2\), with `q₁ ⊆ q₂` and `t.Invariant e`.
Then \(Q_1(F) \subseteq Q_2(F)\) and the height vector of `J₂` is the orthogonal projection of
the height vector of `J₁` onto the flat of `T₂`. This is the computation between formulas (15)
and (16) in the proof of Proposition 6.9 of Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5,
pp. 1807–1808, with Arthur's heights (Arthur, *The local behaviour of weighted orbital
integrals*, Duke Math. J. 56 (1988), §1).

The Lean proof does not use the hypothesis `T₁ ⊆ T₂`, nor a common maximal torus of the two
parabolics, nor an inclusion of the Levi \(L_1\) in \(L_2\).

## Inclusion of the parabolics

1. `range_targetMapLinear_le`: over the separable closure \(\bar F\), the tangent image of
   \(Q_1\) lies in that of \(Q_2\). By the field `Inherited.Parabolic.lie`, an expanded tangent
   vector `Y.C.expand (X, z)` lies in the image for \(Q_i\) exactly when its root coordinates off
   \(q_i\) vanish, and `q₁ ⊆ q₂`.
2. `lie_le_via_range`: the tangent submodules over \(F\) of the two subgroup functors satisfy
   \(\mathrm{Lie}(Q_1) \le \mathrm{Lie}(Q_2)\). By `SubgroupFunctor.lie_eq_range` each is the
   range of the differential `Lie.targetMapLinear Qᵢ.p F`. For \(x\) in the first range,
   `Lie.kernelScalarExtension`, `Lie.kernelScalarExtension_tmul` and
   `GroupScheme.lieKernelHomLinear_map` show that the image of \(1 \otimes x\) in the Lie
   algebra over \(\bar F\) lies in the range of the differential of \(Q_1\), hence by step 1 in
   that of \(Q_2\). `Lie.targetMapLinear_kernelScalarExtension` writes the preimage as the image
   of an element of \(\bar F \otimes \mathrm{Lie}(Q_2)\), so \(1 \otimes x\) lies in the range of
   the base change of the differential of \(Q_2\). Then
   `Lie.AdBaseChange.mem_range_of_one_tmul_mem_range_baseChange` gives \(x\) in the range over
   \(F\).
3. `range_i_le_levi`: the Levi `Y.i` of the inherited data lies in the Levi
   `J.Q.l ≫ J.Q.p` of every rational parabolic, by `J.inclusion` and `J.Q.inclusion`.
4. `range_le_of_roots_subset`: \(Q_1 \le Q_2\) as subgroup functors. By
   `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` there are cocharacters
   \(\chi_1, \chi_2\) with \(Q_i = P(\chi_i)\) and \(L_i = Z(\chi_i)\). There is also a
   cocharacter \(\tau\) with \(M = Z(\tau)\), from the first parabolic in `Y.parabolics`. Since
   \(\tau\) lies in \(Z(\tau) = M \subseteq L_2 = Z(\chi_2)\), `Dynamic.range_le_centralizer_symm`
   puts \(\chi_2\) in \(Z(\tau) = M \subseteq L_1 = Z(\chi_1) \subseteq P(\chi_1)\). The Lie
   criterion `parabolic_le_parabolic_of_lieKernel` then gives \(P(\chi_1) \le P(\chi_2)\). It
   applies with the proved statements `dynamicSmooth`, `dynamicConnected` and
   `lieSubgroupEquality`, and its tangent hypothesis is step 2.
5. `nestHom`, `nestHom_comp`, `map_nestHom`: the morphism \(Q_1 \to Q_2\) over \(G\), obtained
   from step 4 by `SubgroupFunctor.IsRepresentedBy.liftOfLE` because \(Q_2 \to G\) is a closed
   immersion. `rationalPoints_range_le` is part 1 of the statement.

## Projection of the heights

6. `leviHom`: the morphism \(j : L_1 \to L_2\) defined as the composite
   \(L_1 \to Q_1 \to Q_2 \to L_2\) with the Levi projection `J₂.Q.retract`.
7. `retract_comp_character`: the two maps \(Q_1 \to L_2\), through `nestHom` and
   `J₂.Q.retract`, and through `J₁.Q.retract` and \(j\), agree after every rational character
   of \(L_2\). They agree on \(L_1\) by `J₁.Q.retract_spec`, and a morphism from \(Q_1\) to
   \(\mathbb G_m\) is determined by its restriction to the Levi (`hom_eq_to_splitTorus_of_levi`).
8. `valuationHeight_retract` and `height_eq_comp_leviHom`: \(H_{Q_2}(g) = H_{Q_1}(g) \circ j^*\) on the
   rational characters of \(L_2\). Write \(g = p_1(c)\,k\) with \(k\) in the special compact,
   by the covering of \(Q_1\). Then \(g = p_2(\mathrm{nestHom}(c))\,k\), and
   `LocalParabolic.height_eq` computes both heights from the Levi components of \(c\). Step 7
   and `valuationHeight_map` compare them. This follows `ParabolicPair.valuationHeight_retract`
   in `Langlands.Endoscopy.Weighted.LeadingHeightProof`.
9. `point_leviHom` and `restrict_leviHom`: for a rational character \(\chi\) of \(L_2\), the
   lattice characters `LeviHeight.restrict` of \(j^*\chi\) on the chart of `J₁` and of \(\chi\) on
   the chart of `J₂` coincide. Take a torus point \(z\) of the chart of `J₁`.
   `Chart.Restricts.torus_reverse` for `J₁.restricts` and `Chart.Restricts.torus` for
   `J₂.restricts` give a torus point \(b\) of the chart of `J₂` with the same character values
   and the same image in \(G\). Since \(Q_2 \to G\) is a monomorphism, \(z\) maps through
   \(L_1 \to Q_1 \to Q_2\) to the image of \(b\) in \(Q_2\), so \(j(z) = b\) by
   `J₂.Q.retract_spec`. Then `Chart.character_point` and `Chart.character_ext` conclude.
10. `heightVector_eq`: part 2 of the statement. Since `J₂.L.eval t e` is injective (the field
    `height`), it suffices to compare evaluations. `Chart.eval_projection` evaluates the
    projection of `J₁.heightVector g` on \(\chi\) as the pairing of `J₁.heightVector g` with
    `LeviHeight.restrict J₂.L.p J₂.L.L χ`. It uses `t.Invariant e` and the restriction of the
    transport to the subsystem of `J₂`, from `Chart.Restricts.subsystem` and
    `Chart.Subsystem.restricts`. On the other side, `eval_heightVector` evaluates
    `J₂.heightVector g` on \(\chi\) as \(H_{Q_2}(g)(\chi)\). By step 8 this is
    \(H_{Q_1}(g)(j^*\chi)\), the pairing of `J₁.heightVector g` with
    `LeviHeight.restrict J₁.L.p J₁.L.L (j^*χ)`, and step 9 identifies the two lattice
    characters.

`nestedParabolicViaDynamics` combines steps 5 and 10.
