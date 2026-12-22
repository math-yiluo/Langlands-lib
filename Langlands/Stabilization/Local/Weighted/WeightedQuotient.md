# The linear representative of the endoscopic integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.15, pp. 257–258, define the endoscopic integral by lifting a geometric distribution to a family of stable distributions on endoscopic data of the Levi. In test and distribution measure coordinates, let $U_i$ be the allowed stable distribution subspace for datum $i$. With test transfer $T_i$ and individual weighted integral $I_i$, the maps `leviTransferSum` and `weightedFamilySum` are

$$T(d)=\sum_i T_i^*(d_i),\qquad S(d)=\sum_i I_i(d_i).$$

Here the finite product of the $U_i$ represents the direct sum. The individual $I_i$ can be taken from `endoscopicWeighted` with the appropriate source index. `endoscopicIntegral` first chooses a linear section of $T$ onto its range, composes it with $S$, then extends the resulting map linearly to the entire distribution space. Its intended domain is the image of $T$. The values outside that image are arbitrary. In the application MW I.5.7 gives surjectivity onto the geometric distributions in question.

`RelevantInductions` records the placements of a common relevant Levi datum, its space of stable distributions and its group of linear automorphisms. Each placement has a target index and an induction map. Two placements may have the same target even if their induction maps differ, as stressed in the remark after MW I.5.7(5), p. 135.

`weightedRelations` describes the three kinds of vectors used in the kernel argument of II.1.15, in coordinates for I.5.7(3)–(5).

* The subspaces $N_i$ collect distributions induced from irrelevant Levi spaces.
* At a relevant placement take the induction of $x\delta-\delta$ for an automorphism $x$. This uses action differences as generators for the non-invariant part. In an averaging model the difference of a vector from its average is a linear combination of these generators.
* At two placements of the same datum take the difference of the two inductions of an invariant distribution.

The inclusion of the transfer kernel in the span of these vectors is a hypothesis of `WeightedQuotientLaws`.
