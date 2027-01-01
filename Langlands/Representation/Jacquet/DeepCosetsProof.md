# One expansion for a Levi test and all its central translates

`Langlands.Jacquet.DeepLevel.deepCosets` proves `DeepCosetsStatement`.
The proof combines a disjoint coset decomposition with the integral
formula for the right Hecke action along a continuous homomorphism.
It uses the density convention of `DeepCosets` for a left Haar measure.

Let \(J=\iota^{-1}K\), assumed compact. Write \(D_H\) and \(D_G\) for
`haarScale` on the two groups and \(e_J=1_J/\nu(J)\),
\(e_K=1_K/\mu(K)\). The right coset densities are
\[
 E_J(h)(y)=D_H(h)e_J(yh^{-1}),\qquad
 E_K(g)(x)=D_G(g)e_K(xg^{-1}).
\]

## Choosing the representatives and coefficients

`normalized_expansion` applies
`RenardTestDecomposition.leftInvariantExpansion` to the left
\(J\)-invariant test \(f\). This gives \(f=\sum_i b_i 1_{Jh_i}\).
The disjoint cosets \(Jh_i\) have union exactly the nonzero locus of
\(f\), so the representatives lie there and are distinct. Reindex by
the finite set \(S\) of representatives. Extend \(h_i\mapsto b_i\)
by zero to a function \(b\) on \(H\) and put
\[
 c(h)=\frac{b(h)}{D_H(h)\nu(J)^{-1}}.
\]
Compactness and openness give finite positive mass and the scale has a
multiplicative inverse. Evaluating the sum with `eval_sum` and using
\(y\in Jh\) exactly when \(yh^{-1}\in J\) gives
\(f=\sum_{h\in S} c(h) E_J(h)\).

`mass_one` uses `integral_mul_right_test` to cancel the scale at \(h\)
with that at \(h^{-1}\), leaving the integral of the normalized subgroup
indicator. Thus \(\int_H E_J(h)(y)\,d\nu(y)=1\).

## Lifting a single coset

For fixed \(n\), `liftLinear` acts on an arbitrary test at the chosen
level by left translation by \(a^n\), multiplication by \(\delta\), and
the right Hecke action on the normalized indicator \(e_K\). Additivity
comes from the nonunital module action. `rightModule_smul_test` gives
linearity over \(\mathbb C\).

For the input \(E_J(h)\), the integrand in
`Homomorphism.rightModule_integral` at an ambient point \(x\) is
\[
 D_G(\iota(y))\,\delta(y)\,E_J(h)(a^{-n}y)\,e_K(x\iota(y)^{-1}).
\]
The lemma `kernel` factors this expression. It vanishes
unless \(j=a^{-n}y h^{-1}\) belongs to \(J\). On this set centrality gives
\(y=j a^n h\). The weight is trivial on \(j\), the ambient Haar scale is
one on \(\iota(j)\in K\), and right invariance of \(e_K\) removes
\(\iota(j)^{-1}\). Thus the integrand is
\[
 \delta(a^n h)\,E_K(\iota(a^n h))(x)\,E_J(h)(a^{-n}y).
\]
By left invariance and `mass_one` the last factor integrates to one.
This proves `lift_coset`. Applying `liftLinear` to the original finite
expansion now gives, for every \(n\geq 0\),
\[
 L.\mathrm{lift}(\mu,\nu,n)=
 \sum_{h\in S} c(h)\,\delta(a^n h)\,E_K(\iota(a^n h)).
\]
Only the image cosets and their Jacquet weights vary with \(n\).
