# The outer radical in a nested parabolic

For \(L\le J\), multiplication identifies \(P_L\) as a scheme with the product \((P_L\cap M_J)\times U_J\) of the parabolic in the outer Levi and the outer unipotent radical. This decomposition underlies the comparison of normalizations for nested Levi restrictions in Delorme’s (3.5)–(3.6). [On the spectral theorem of Langlands, §3.3, p. 14](https://doi.org/10.1016/j.aim.2023.109107)

`range_innerParabolicFactor_eq` identifies the inner parabolic map with the inverse image of \(M_J\) under the inclusion \(P_L\to P_J\). For a point of \(P_L\) mapping into \(M_J\), the outer Levi retraction recovers its Levi point. The pullback description makes this point lie in the inner parabolic, giving the inverse-image equality on every test scheme.

`outerRadicalFactorization` lifts \(U_J\) to \(P_L\) by the nested radical containment theorem. The two-factor multiplication isomorphism of \(P_J\) then pulls back along \(P_L\to P_J\), using the lifted radical and the actual inverse image of \(M_J\). The comparison of representatives replaces the inverse image by the specified inner parabolic.
