# The signed induction comparison is invertible in fixed rank

Fix the standard parabolic $P$ indexed by $K$ and the opposite parabolic $Q$ supplied by a standard cocharacter. Use rational points of the Levi scheme as coordinates for both. For finite-length Levi representations all of whose irreducible subquotients have rank $t$, `rationalRankInductionIso` gives the natural isomorphism

$$D_t i_Q \simeq i_P E_t.$$

Here $D_t$ and $E_t$ are the ambient and Levi terminal functors at cuspidal rank $t$. The construction assumes $t\leq |K|$, a representative of the relative Weyl element in the face comparison, rational Aubert exactness and equality of the lengths of the two Aubert face functors on irreducibles. This is an internal fixed-rank form of the induction comparison of AGIKMS, Theorem B.2.3(5).

The two preservation lemmas `rationalStandardInduction_finiteRank` and `rationalOppositeInduction_finiteRank` first use finite-length preservation by pullback and normalized induction. For either parabolic, a map into induction from an object of another rank corresponds under Frobenius reciprocity to a map from its Jacquet restriction into the coefficient. Restriction preserves the source rank, hence the latter map vanishes. The incoming-map test `rationalFiniteRank_of_hom_zero` now proves the asserted rank for induction.

With these preservation results, the rank equivalences for both groups, the rank statement for opposite restriction and `rationalRankFaceIso` give the result by `directInductionIso`. The identity `rationalRankInductionIso_hom` identifies the forward component definitionally with `rationalRankMate`. Consequently `rationalRankMate_component` describes this same comparison whenever the component action and Levi compatibility hypotheses of that theorem hold. In particular, passing to the natural isomorphism maintains the exterior sign.
