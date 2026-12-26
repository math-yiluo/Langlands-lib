# Proof of independence of twisted adelic characters

The theorem `adelicCharacterIndependence` proves
`AdelicCharacterIndependenceStatement`. This is the global test independence
argument motivated by Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. II, X.5.4, printed pp. 1212–1213, with the twist
convention of X.5.1, printed p. 1204. It handles finite linear relations,
including those in an infinite family.

## From ordinary convolution to a translated twisted trace

For \(h,k\) in the group coordinate, take
\((h*k)(x)=\int h(y) k(y^{-1}x)\,dy\) with left Haar measure. The closure
results in `Global.AdelicTestConvolution` preserve the smooth test condition
and both compact finiteness conditions. For a continuous linear functional
\(\ell\) and a vector \(v\), the matrix coefficient
\(g\mapsto\ell(\rho(g)v)\) is continuous. Apply
`rightConvolution_convolutionIntegral` to this function at the identity.
Using the defining weak integral, first with \(\ell\) and then with
\(\ell\circ\rho(y)\), gives
\[
  \ell(T_{h*k}v) = \ell(T_h T_k v).
\]
The continuous dual separates points, so the operators agree. In particular,
writing \(M\) for the test-generated subspace and \(B(k)=(T_k U)|_M\),
we have \((T_h|_M) B(k)=B(h*k)\).

There exists a nonzero \(T_h\), since otherwise \(M\) would be zero and
could not be simple. Its restriction to \(M\) remains nonzero by continuity
and density. So does the restriction of \(T_h U\), since \(U\) is onto.
Both restrictions have finite rank.

## Extending a relation and isolating one coefficient

Write \(P_i\) for the action of the free algebra of tests on \(M_i\).
For a fixed test \(k\), the function
\(a\mapsto\operatorname{tr}(P_i(a)B_i(k))\) is linear. Given a finite
relation with coefficients \(c_i\), say that it vanishes at \(a\) if
\[
 \sum_i c_i\operatorname{tr}(P_i(a)B_i(k))=0
 \qquad\text{for every } k.
\]
The original relation gives this for \(a=1\). Induction on an algebra
element \(a\) proves that vanishing at any \(b\) implies vanishing at
\(ba\). For a generator \(h\), replace \(k\) by \(h*k\). Scalars and
addition use linearity. Products follow by two successive applications
with a change of the left factor. Thus vanishing holds everywhere.

Fix an index \(i\) of the relation. Choose \(k\) with \(B_i(k)\ne0\).
Discard indices whose \(B_j(k)\) vanish. On the remaining finite family
`finiteRankSeparation` applies by simplicity, pairwise inequivalence and
the existence on each module of a nonzero finite-rank ordinary test action.
It produces one \(a\) giving trace one at \(i\) and zero at each other
remaining index. The discarded indices still contribute zero. The relation
at \(a\), evaluated at \(k\), now reads \(c_i=0\).
