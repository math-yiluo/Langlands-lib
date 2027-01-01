# Equivariant polynomial selectors for matrix Jordan components

Given a matrix \(x\) and a matrix \(s\) whose linear endomorphism is the Jordan semisimple part of that of \(x\), `selector` produces a clopen domain \(D\) containing \(x\) and a continuous map on it given by \(r(a)=q_a(a)\). The polynomial coefficients depend on the characteristic coefficients used in `UnitConjugation.semisimplePolynomialSelector`. The domain is stable under conjugation by units and the map is equivariant because these characteristic coefficients are invariant and conjugation is an algebra homomorphism.

The selection theorem initially gives a matrix \(S=q_x(x)\) such that \(x-S\) is nilpotent. Every selected value satisfies a fixed separable polynomial, so the endomorphism induced by \(S\) is semisimple. It commutes with the nilpotent remainder because it is polynomial in \(x\). Uniqueness of the Jordan decomposition after `Matrix.toLinAlgEquiv'` yields \(S=s\).

The two conclusions of `SeparableSlice.rigidity` apply to this polynomial. Near \(s\), a selected value commuting with \(s\) equals \(s\). Also, if \(s\) commutes with \([s,b]\) then it commutes with \(b\). The former assertion will make the slice open, and the latter gives transversality.
