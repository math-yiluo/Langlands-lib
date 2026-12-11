# Finite adelic equivariance of the exceptional Eisenstein residue

`kpExceptionalResidue_rightTranslation_of_infinite_eq_one` proves `KPExceptionalResidueFiniteEquivariance`,
\(\theta(R(h)f)=R(h)(\theta f)\) for an Eisenstein section \(f\) and a cover element \(h\) whose
archimedean projection is the identity. Here \(\theta\) is the normalized residue used in the
construction of the exceptional representation in Kazhdan and Patterson, *Metaplectic forms*,
§II.2, Theorem II.2.1, p. 118. The lemma assumes the chamber expansion of the continued series,
its meromorphicity, and the residue limit along a nontrivial filter.

The proof uses the finite set of Iwasawa height increments for right multiplication by the
projection of \(h\). Smooth interpolation on this finite set gives sections \(f_s\) whose sum is
\(R(h)f\). The flat family of \(f\), evaluated at \(x h\), is the sum of the flat families of
\(f_s\) at \(x\) with coefficients \(\exp(\sum_i s_i\nu_i)\).

Absolute convergence permits exchanging this finite sum with the Eisenstein sum in the dominant
chamber. The identity theorem extends the expressions for the series of \(R(h)f\) at \(g\) and the
series of \(f\) at \(g h\) to their common domain of holomorphy. The coefficients in both
expressions tend to \(1\) at the exceptional parameter, so the normalized limits of both
expressions equal \(\sum_s \theta(f_s)(g)\).
