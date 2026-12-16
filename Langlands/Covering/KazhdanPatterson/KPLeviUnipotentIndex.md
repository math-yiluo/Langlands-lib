# The finite unipotent index in the coefficient comparison

`KPLeviClass.unipotentIndex B F` consists of classes of nonidentity elements
of the Levi with semisimple part $1$, over a field of characteristic zero.
Every block has characteristic polynomial $(X-1)^{r_i}$ by the nilpotence
of the difference from the identity and `EllipticStar.shifted_unipotent`.
Finiteness follows by the fixed-polynomial rational class bound in
`KPLeviCompactClasses` applied to each block. `rep` chooses a unipotent
representative of each class. `mk_unipotent_pow` follows from conjugacy
of the unipotent factor to its positive powers. Thus powers of the chosen
representatives still give the original classes, without repetitions.

The scalar reduction is motivated by Mezo, *Comparisons of general linear
groups and their metaplectic coverings II*, p. 571, proof of Theorem A(ii).
Assume the `CoefficientDescent` formulas, $r>1$ and `KPMezoAssumptionOne`.
For a supported $x$ with block-scalar semisimple part $s$, put $u=s^{-1}x$.
`CoefficientDescent.strip_scalar` proves
$$
s(u)=1,\qquad a([x])=a([u]),\qquad b([x^n])=b([u]).
$$
Indeed, the semisimple part is compatible with scalar multiplication, and
$u$ has the required support because $1$ is primary and integral everywhere.
The centralizer in the block norm-one group is that entire group for either
semisimple part, by commutation of each scalar with its block after base
change. Both unipotent orbits are the Levi orbit of $u$. For the covering
coefficient use the centralizer and orbit formulas for powers, writing
$[u]=[u^n]$ first.

`nontrivialComparison_of_unipotent` consequently needs $a(i)=b(i)$ only
on this finite index in the single-block scalar case. It assumes comparison
for the remaining cases of nonidentity unipotent orbits, namely proper Levis
or nonscalar semisimple parts. The descent formulas themselves are hypotheses.
