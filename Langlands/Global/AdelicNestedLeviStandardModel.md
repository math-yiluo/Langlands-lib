# The common standard Levi inside a nested parabolic

For \(L\le J\), the parabolic \(P_L\cap M_J\) has the same standard Levi \(M_L\) as \(P_L\). Its unipotent radical is the intersection \(U_L\cap M_J\). These identifications are used in Delorme’s restriction (3.5)–(3.6) and in the relative Eisenstein series of (4.2). [On the spectral theorem of Langlands, pp. 14 and 16–17](https://doi.org/10.1016/j.aim.2023.109107)

`range_innerParabolic_eq` identifies the range of the actual inner parabolic on every test scheme. The factor through \(P_L\) gives one inclusion. In the other direction, a point of \(M_J\) whose image lies in \(P_L\) is recovered from its lift in \(P_J\) by the outer Levi retraction.

`nestedLeviStandardModel` uses the represented parabolic intersection theorem to obtain a parabolic, Levi and radical model in \(M_J\). The parabolic ranges give an isomorphism to the prescribed inner parabolic. The inclusion of the smaller standard Levi into the outer Levi reduces the intersection of the two Levi ranges to the smaller range, giving the isomorphism from \(M_L\). Transporting the multiplication and the radical along these isomorphisms gives the rational Levi \(M_L\) in the prescribed parabolic, with the stated radical range.
