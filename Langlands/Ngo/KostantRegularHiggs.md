# Regular Higgs fields on pinned forms

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3 and
Lemma 2.2.5, pp. 31–32, places the square root construction in the
regular open of the quotient. `ToralTwist.KostantPair.regularHiggs`
specializes the construction to an outer form of a split pinned
group in good characteristic. It takes proofs of
`TwistedRegularOrbitStatement` and `KostantSquareRootStatement` as
arguments. It also takes the twisted Kostant pair, dilation data,
line twists of the Lie scheme and characteristic base, an isomorphism
from the tensor square of the chosen root to the twisting line, and
a parameter in the twisted base.

The resulting `Hitchin.SquareAction.Section` retains the Higgs pair,
its characteristic equation and its values in square root frames.
`regularHiggs_fieldOpen` proves that the open of regularity is the
whole base. The relevant regular open in the twisted Lie scheme is
the line twist of `KostantPair.regular`, the interior of the image
of the adjoint orbit map of the section.

## Stability and regularity

* `EtaleRightTorsor.opens_ext_in_frames` compares opens after passing
  to an étale cover with outer frames. Every point lifts to that cover.
* In these frames `TwistedRegularOrbitStatement` identifies the regular
  open with the split regular locus. The frame formulas for the scalar
  and adjoint actions reduce stability to `lieLocusDilation` and
  `lieRegularStatement`. This proves `regular_stable` and
  `regular_invariant`.
* `Hitchin.Dilation.Commutes.stableOpen` transfers adjoint invariance
  to a line twist. Around each point, choose a frame of the twisting
  line. The chart formulas identify the inverse images of the twisted
  open before and after the action with the corresponding inverse
  images on the original scheme.
* `regularHiggs_of_squareRoot` descends smoothness of the group from
  the split charts, giving flatness and local finite presentation.
  It applies `KostantSquareRootStatement` with the principal cocharacter.
  The smooth orbit hypothesis places the section in the regular open,
  so the field satisfies the required open condition. The invariance
  just proved makes this independent of the point of the torsor used
  to test regularity. The definition chooses a witness to this existence
  result at the given parameter.
