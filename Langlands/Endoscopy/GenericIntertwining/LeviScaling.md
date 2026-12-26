# Scaling from the same-Levi normalization

The reduction of AGIKMS v3, §§2.1–2.3, uses the unnormalized Weyl integral, whereas the normalized operator of §1.7 is formed by translating a same-Levi operator. This module derives the scaling law on their common regular locus, using the decomposition of the Weyl integral and the compact picture of `SameLeviContinuation`.

Fix a Weyl lift \(w\) from \(P\) to \(Q\) and put \(P'=w^{-1}Qw\). For a meromorphic same-Levi family \(L_z\), `levi_quotients` takes the denominator for the pair \((P,P')\). The nonzero locus contains a punctured neighborhood of each complex parameter by the identity theorem. After multiplication by this denominator the image of a flat section is a finite combination of flat sections with entire coefficients. Since the representative belongs to the compact subgroup, the translated sections also have constant compact restriction. This gives analytic quotients on all scalar tests of the compact restriction of \(L(w)L_z(P,P')\).

`IntegralFamily.LeviPresentation` specifies this meromorphic input, a same-Levi quotient measure whose pushforward has the counted mass and invariance, and the integral formula on an accumulating part of the initial region. On that part `integrates_iff_realizes` and `weylDecomposition` identify the Weyl operator \(J_z\) with the translated same-Levi operator. `LeviPresentation.decomposition` continues the equality by analytic quotients. Near any parameter it holds eventually on the punctured regular locus, allowing the two denominators to differ.

Suppose the normalized same-Levi entry equals \(r_z^{-1}L_z(P,P')\) on a punctured neighborhood of zero. Then `normalized_smul` gives

\[
   N(w,\pi_z)f = \kappa_z r_z^{-1} J_z f.
\]

`LeviPresentation.regularScaling` yields `Lift.RegularScaling` for a prescribed ratio when the ratio equals \(\kappa_z r_z^{-1}\) there, the correction is analytic at zero and the normalized same-Levi entry passes the flat analyticity tests. The same-Levi normalization formula, scalar comparison and these regularity conditions are inputs. The Weyl scaling formula follows from them.
