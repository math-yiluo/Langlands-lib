# The relative unit in the regular centralizer

This gives a scalar extension argument for the comparison of polarizations
in the regular case of Kottwitz, *Points on some Shimura varieties over
finite fields* (1992), §18, Lemma 18.1, pp. 439–440. Write $g$ for the
rational similitude, $K$ for the centre of the division algebra $A$, and
$S=K[g]$. The coefficient ring $F$ can be any commutative rational algebra.
`VirtualForms.inclusion` extends the inclusion of $S$ into $A$ to $F$.

`VirtualForms.exists_fixed_unit` compares two perfect alternating forms
$B,H$ on $F\otimes_{\mathbf Q} A$ with common adjoints for left
multiplication. Assume that for $B$ the right action of $S$ has adjoint
given by the involution and that the same holds for $H$ on $g$.
Then the unit $d$ characterized by $B(x,yd)=H(x,y)$ commutes with $g$.

As in `HarrisKottwitzVirtualChangeCommutantProof`, regularity expresses
every element commuting with $g$ as a polynomial in $g$ over $K$.
`baseChangeElementCentralizer` transports this description to $F$ by
flatness over the rational field. Both $d$ and its inverse therefore lift
to the scalar extension of $S$. The adjoint identity for the right action
extends by linearity to this entire algebra. Applying it to the lift of
$d$ and using self-adjointness of the comparison unit proves that the
lift is fixed by the extended conjugation.
