# Matching a twisted conjugator to the residue embedding

A crystalline comparison chooses its embedding of the coefficient field into the fraction field of the Witt vectors. The reduction of this embedding can differ from the one used for the geometric test. `markingShift` chooses one integer $s$ via `CrystalPeriod.exists_periodShift`, with the geometric reduction fixed by `exists_traitReduction`. By `markingShift_spec`, composing the geometric reduction with the $s$-fold arithmetic Frobenius on the coefficient integers gives the reduction induced by the comparison. The choice is independent of the conjugator.

Write $F$ for the coefficient Frobenius on the group of extension points. The operator `markingBack` sends $y$ to $F^{-1}(\delta^{-1}y)$. The two inverse identities follow by functoriality of coefficient change. In particular, if $z$ is this backward step then $\delta F(z)=y$, so

$$ F(z^{-1}\delta F(z)) = y^{-1}\delta F(y). $$

`twist_iterate_markingBack` iterates this calculation. Thus for $z$ obtained by taking $s$ backward steps, the twist by $F^s$ of its test entry is the original test entry. This is the direction of the shift needed when comparing the two reductions.

For $g\delta=\delta F(g)$, `markingBack_equivariant` shows by induction that the $s$ backward steps send $gyF^s(k)$ to $gzk$. This describes both the left action of the twisted centralizer and the change of right representative.
