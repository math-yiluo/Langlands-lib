# One completed parameter for the ordinary count

`OrdinarySingleCountStatement` reduces the ordinary comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 1.11.1, to a single equality of counts of the type in §8.2.5. This is an internal consequence of the relative index criterion and the transport of the fixed dual point from the transferred cameral charts.

The orbit's separable closure admits an isomorphism to the closure used for the completed unramified field. One point $\xi$ of the fixed dual torus characterizes `IsCompletedParameter` for **every** such isomorphism. This includes independence of the finite splitting field in the definition, since all possible witnesses yield the same point. The point is fixed before choosing the integral models.

Choose the matching cameral isomorphism of tori and a lift of geometric Frobenius, whose automorphism on the completion preserves the valuation ring. For smooth integral centralizer models with connected special fibres satisfying `IntegralConjugation`, view the two groups of integral points $U,V$ in the ambient rational torus using the isomorphism and write $C=U\cap V$. Both indices are finite and positive. The two completed coset fibres $A,B$ use this same Frobenius. If their twisted skeletons are finite, the twist groupoids are finite and their stable counts have positive real part. The full ordinary comparison is then equivalent to

$$
[V:C] \, \#_{\xi^{-1}} A = q^r [U:C] \, \# B.
$$

Here $q$ is the size of the residue field, $r$ the resultant exponent, and both counts include automorphism denominators. The inverse in the weight is built into `CosetFibre.weighted`. The statement leaves the construction of the models with the required conjugation property, the finiteness of the twisted skeletons and the equality of counts open.
