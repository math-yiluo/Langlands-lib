# Finite Teichmüller sums in a Witt tensor product

For a basis \(b\) of \(K/k\) and a \(W(k)\)-module \(M\),
`Expansion.teichTensor` is the \(W(k)\)-linear map
\[
 \bigoplus_i M \longrightarrow W(K)\otimes_{W(k)}M,\qquad
 (m_i)\longmapsto\sum_i [b_i]\otimes m_i.
\]
`teichTensor_surjective` proves surjectivity when \(K\) is perfect of
characteristic \(p\) and \(p^n M=0\) for some \(n\).

For a simple tensor \(w\otimes m\), expand the zeroth coefficient of
\(w\) in the basis. Lift both the coefficients and basis elements by
Teichmüller. The difference between \(w\) and this sum is \(pv\) by
Mathlib's `WittVector.mem_span_p_iff_coeff_zero_eq_zero`. The lifted
coefficients from \(k\) can be transferred to the second tensor factor.
The remainder is \(v\otimes pm\), so induction on the exponent killing
\(m\) finishes. Additivity gives the general case.

This internal tensor argument is for the perfect-field comparison of
covectors, in the setting of Fontaine, *Groupes p-divisibles sur les
corps locaux*, Chapter III, §1.2, printed pp. 125–126. It only uses finite
sums, even for an infinite field basis.
