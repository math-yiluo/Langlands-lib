# Power double cosets in rank two

`kpRankTwoTamePowerAction` proves `KPRankTwoTamePowerActionStatement` by specializing `KPPrincipalSeriesCharacter.hasRankTwoStandardAction` to the given spherical genuine representation and its embedding into the principal series. The open subgroup used in the statement has underlying subgroup equal by definition to the range of the integral lift. Thus the fixed-space hypothesis supplies exactly the nonvanishing needed for the specialization. Irreducibility and admissibility need no further use here.

The pair is the pair of power parameters of the given inducing character. The Hermitian condition follows in the unitarizable case. For any Haar measure the standard tests act on integral fixed vectors by $\sqrt q\,(z_0+z_1)$ and $z_0z_1$. As computed in `KPRankTwoStandardAction`, the first coefficient includes the reciprocal of the linear half modulus at $(1,0)$ and the second comes from the central scalar power lift.
