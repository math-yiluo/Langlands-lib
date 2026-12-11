# Exponentials in the identity component of an elliptic Cartan

Let \(B\) be the Cartan subgroup of an elliptic Cartan subalgebra and let
\(H=(\,{}^0G\,)^\circ\). The theorem
`exists_cartanZeroExpToSubgroup_of_mem_zeroGroupIdentityComponent` expresses each
element of \(B\cap H\) as \(\exp X\) for \(X\) in the Cartan of the norm-one Lie
algebra. Inside \(H\), the compact Cartan subgroup is identified with \(B\cap H\)
by `compactCartanSubgroup_zeroCartanSubalgebra` and
`compactCartanSubgroup_identityComponentCartan`. The norm-one subgroup of \(H\)
is all of \(H\), so `ellipticCartanSubgroupExp` applies. The comparison of
exponentials under the Cartan Lie algebra identification gives the claimed
exponential in \(B\).

The range theorem `range_cartanZeroExpToSubgroup` then puts each exponential in
\(B^\circ\). The inclusion \(B\hookrightarrow{}^0G\) sends \(B^\circ\) into
\(H\) by continuity. Pulling back both inclusions by the cover projection proves
`rhoCoverOnCartanIdentityComponent_eq`. The resulting continuous group
equivalence `rhoCoverCartanComponentEquiv` acts as the identity on the underlying
cover points. It lets a numerator formula over \(B^\circ\) be used over \(B\cap H\).
