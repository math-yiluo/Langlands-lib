# Standard factors with separated angular exponents

`AngularFactors` retains the two representatives in the real standard image
and specifies the behavior of their traces under $z\mapsto -z$. The left
representation has an alternating invariant form, determinant one and odd
trace. The right one has a symmetric invariant form and even trace. In even
right dimension the prescribed sign is the right determinant. In odd right
dimension it occurs in the standard embedding and the right determinant is one.
`AngularFactors.standardImage` forgets the angular conditions.

`Discrete.angularFactors` constructs such representatives from the discrete
rows of `ProductRealProjection`. It uses their invariant forms, the product of
the symplectic determinants and the determinant of the whole sum to obtain
the required parity and determinant identities. In odd dimension `realOddTwist`
moves the sign to the embedding without changing the circle trace.

For any pair satisfying these conditions, `AngularFactors.trace_eq` computes
the right trace as the even projection of the total trace. Hence
`AngularFactors.circleTrace_iff` compares a proposed list of weights with the
actual right factor in either dimension. The proof uses angular parity as
part of the hypotheses on a given pair. It proves existence of such pairs,
without classifying all possible presentations of the sum.
