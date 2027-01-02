# Elimination among positively graded fields

This module derives an elimination procedure for the linear fields in `LinearFieldDistributionVanishing`. Write $D_i$ for differentiation along $L_i x$. Functions of bounded derivative length are closed under addition, multiplication and subtraction, by induction using the product rule. Each linear form $\ell$ has bounded derivative length. In fact, the derivative of $\ell(Ax)$ along the $i$th field is $\ell(AL_i x)$. If $A$ has weight $w$ for the commutator with $H$, the product $AL_i$ has weight at least $w+1$ when nonzero. The finite spectrum of the commutator gives the bound, starting at the identity of weight zero.

A `Relation` consists of a smooth field $F$ with components of bounded derivative length, a real function $v$, and the existence of a smooth multiplier $b$ with imaginary part $v$ such that
$$
S(d a(F))=S(ba)
$$
for each joint eigengerm $S$ and sufficiently localized test $a$. The original fields satisfy such relations. Relations subtract, and multiplying a field by a real function $p$ of bounded derivative length gives a new relation. The multiplier changes to $pb-dp(F)$ by the product rule, so its imaginary part becomes $pv$.

Suppose every point of a nonempty set $Z$ admits a real linear combination with zero field value and nonzero combined imaginary part. The lemma `eliminate` produces one relation whose field vanishes on all of $Z$ and whose imaginary part is nonzero somewhere on $Z$. During elimination the hypothesis need only hold where a product $q$ of previous pivots is nonzero. Pick a field $F_i$ nonzero at such a point, then a linear form $\ell$ detecting that value. With $a_j=\ell(F_j)$ replace the fields by
$$
G_j=a_iF_j-a_jF_i
$$
and their imaginary parts by the same combinations. Any pointwise relation among the fields gives a relation with the same coefficients among the new fields, and its combined imaginary part is multiplied by $a_i$. Thus we may replace $q$ by $q a_i$. The set of active indices decreases since $G_i$ and its imaginary part vanish. When all fields vanish where $q$ is nonzero on $Z$, choose an index with nonzero imaginary part somewhere there and multiply its field by $q$.
