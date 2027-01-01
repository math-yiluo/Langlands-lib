# Lifting a simultaneous tuple without total proper transfer maps

Let `Z` be a local family with row laws `R`, compatibility `C`, and
grading `A`. `lift_below` supplies a preimage in `Z.transferDomain`
for any simultaneous tuple below degree $n$. The preimage has zero
constant terms in every degree at least $n$. The hypotheses for lifting
are independent of kernel detection.

* `TargetLeading` places the leading proper coordinates of such a tuple
  in the prescribed stable cuspidal spaces.
* `GenericLifting` requires one class in the prescribed proper cuspidal
  space to match each fixed stable cuspidal family over a representative.
  It suffices to solve each lower system on a dense open set. Fixedness
  uses the full automorphism group in the diagram.
* `SourceLifting` realizes prescribed leading representative constant
  terms by a source class in the elliptic transfer domain with zero
  higher constant terms. This is a substantive hypothesis even if the
  unrestricted source admits graded lifts.
* `LocalComparison` is the cuspidal gluing input for the elliptic rows.

In `lift_step` choose a generic lift at each leading representative, using
fixedness of the tuple, and realize their constant terms by a common
source lift. The transferred lift and the given tuple solve the same
generic equations in each leading coordinate. Uniqueness by stable local
constancy identifies those coordinates. The higher ones vanish by the
source bound. Subtracting the transferred lift thus lowers the degree.
At degree zero, the relevant and irrelevant restriction equations imply
cuspidality of the projection. Apply `domainCusp_image` and recover the
whole tuple by injectivity of projection. Induction adds the lifts while
preserving the desired bound.

Boundedness now gives `domainTransfer_surjective`. Together with
`SourceSeparation`, `GenericDetection` and elliptic inversion,
`domainEquiv` identifies the entire domain of elliptic matches with the
simultaneous space. Its forward map is `domainTransfer`. The domain may
be a proper subspace of the orbital quotient.

This is a version of the descending construction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.2, p. 76
and I.4.11(i)–I.4.12, pp. 95–97, using the generic lower equations
induced by elliptic solutions.
