# The joint comparison from common parabolics and matched exponents

This is a conditional form of the nonarchimedean reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It uses the normalization of §1.7 and Appendix A.6 in the framework of Arthur (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.

`CommonParabolics` asks for a closed parabolic containing each ordered adjacent pair with Levi the unique separating Levi and with continuous Levi projection. `MatrixGeometry` combines this with the split matrix and centralizer hypotheses, the compact subgroup condition on each radical, a continuous frame, matched exponents with the residue degree, a continuous integer character of the splitting field units nonzero on the chosen torus parameter, and generation of the small Levi up to powers by compact subgroups and split central torus values.

`finite_and_geometry` proves finiteness by the injection into nilradical weight sets from `ChamberDetection`. It obtains continuity of the inducing height from the open compact subgroup in the Iwasawa data. For an adjacent pair the larger Levi contains the smaller one, so its parabolic projection fixes the smaller Levi. `CommonProjection.extendsCentral` then supplies the extensions of the two-term height characters by graded determinants and descent. This proves all the conditions of `LeviGeometry`.

`joint_of_matrix` gives a joint normalized value. `matrix_ordinary` and `matrix_exceptional` apply the line comparison to that value, including the conjugated target in the exceptional case. They retain the measured unramified gallery, the matrix geometry, the hypotheses on signed transport, inversion data and standardness, and the checks on the two changes of test window.
