import Langlands.Endoscopy.Weighted.SimplyConnectedPassage
import Langlands.Endoscopy.Weighted.CoverSubtorusSpace
import Langlands.Endoscopy.Weighted.CoverRestrictedRootProof
import Langlands.Endoscopy.Weighted.CoverDerivedCocharacterProof

/-!
# The passage to the simply connected cover for the actual Levi heights: proof

This module proves `SimplyConnectedPassageStatement` (module
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi`; Waldspurger, Math. Ann. 343 (2009), §4.4,
p. 147) by assembling four results:

* `simplyConnectedPassage` (module `SimplyConnectedPassage`) derives the statement from
  `CoverRestrictedRootStatement` and `CoverSubtorusSpaceStatement`;
* `coverRestrictedRoot` (module `CoverRestrictedRootProof`) proves
  `CoverRestrictedRootStatement`;
* `coverSubtorusSpace_of_coverDerivedCocharacter` (module `CoverSubtorusSpace`) derives
  `CoverSubtorusSpaceStatement` from `CoverDerivedCocharacterStatement`;
* `coverDerivedCocharacter` (module `CoverDerivedCocharacterProof`) proves
  `CoverDerivedCocharacterStatement`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w w'

/-- **The passage to the simply connected cover for the actual Levi heights** (Waldspurger §4.4,
p. 147): for every `l ∈ L_sc(F)`, the weight `v^{L_Q}_R` of the image of `l` in `L_Q(F)` equals
the weight `v^{L_sc}_{R_sc}(l)`. -/
theorem simplyConnectedPassageProof : SimplyConnectedPassageStatement.{u, v, w, w'} :=
  simplyConnectedPassage coverRestrictedRoot
    (coverSubtorusSpace_of_coverDerivedCocharacter coverDerivedCocharacter)

end Langlands.Endoscopy.Weighted
