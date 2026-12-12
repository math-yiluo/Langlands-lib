# Weyl factors for coprime powers tending to the identity

`HasCoprimeResidueOrder v n x` means that \(x\) is a valuation unit and that
some positive exponent \(m\) coprime to \(n\) kills its residue. The
valuation condition \(v(1-x^m)<1\) expresses equality of the residue of \(x^m\)
with one. The lemma `hasCoprimeResidueOrder_of_tendsto` obtains this
condition from convergence \(x^{q^j}\to1\), where \(q>0\) is coprime to \(n\).

The scalar comparison `valuation_one_sub_pow_eq_of_coprime` is a valuation
calculation for the eigenvalue ratios in the orbital integral identity of
Kazhdan and Patterson, *Towards a generalized Shimura correspondence* (1986),
Corollary 5.4. If the residue of the ratio is one, the geometric sum that
relates the two differences has residue \(n\), a unit. Otherwise the residue
has order dividing \(m\), coprime to \(n\), and neither difference vanishes in
the residue field.

The theorem `kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime` diagonalizes
the regular power \(g^n\) over its splitting field. Since \(g\) commutes with
\(g^n\), the same frame diagonalizes \(g\). If the powers \(g^{q^j}\) converge
to one, every eigenvalue ratio \(x\) satisfies \(x^{q^j}\to1\). This forces
\(x\) to be a valuation unit and gives an exponent \(m=q^j\) for the residue
calculation. The product formula for the Weyl discriminant gives equality of
norms over the splitting field. The spectral norm restricts to the base norm,
whose comparisons agree with the residue-normalized absolute value.

The theorem `kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_odd`
uses this equality for the integral unit orbital identity in odd degree. At
each integral conjugate, the corrected star lift agrees with the normalized
splitting evaluated at the \(n\)-th power. The comparison of the integral
test functions then gives the orbital identity with the Weyl factors.
