# Local coordinates of the adèlic Jordan line

`RankTwoMoments.jordanModelScalar P a` is the image of the diagonal idèle of the rational unit `a` at the infinite place of `P`, expressed in its real or complex model. This internal definition relates the Jordan orbit of `KPRankTwoJordanAdeleOrbit` to the triangular coordinates of `KPJointJordanTriangle`.

`eval_jordanDilation_other` shows that varying the local multiplier leaves all other projections of the orbit fixed. The proof evaluates the shear entrywise and uses the fact that the multiplier is one elsewhere.

At the selected place, `model_jordanCompact` realizes the compact factor as a unitary matrix. If the local additive coordinate of `x` is nonzero, `model_jordanDilation` expresses the orbit as the conjugate by that fixed unitary matrix of a triangle with repeated diagonal entry $d$ given by `jordanModelScalar`. The triangle coordinate is the image of the multiplier under the model isomorphism times $d x_v / |d|$, with $x_v$ also in model coordinates. This nonzero factor gives a continuous additive equivalence. The normalization follows by comparing the upper right entries of the triangle and the scalar times the shear.
