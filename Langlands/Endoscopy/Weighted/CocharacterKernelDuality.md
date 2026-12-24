# Restriction to a kernel in cocharacter coordinates

`CocharacterComplex.KernelMap` models an equivariant map from the geometric cocharacters of a torus $T$ to the first lattice of a complex, with image killed by the differential. Pullback of dual points along this map intertwines the contragredient actions and kills the dual differential. The action of $W$ on the geometric dual torus comes from a map $\pi$ to the absolute Galois group.

Let $E/F$ be a finite Galois splitting field inside the separable closure $K$. The proof of `fixed` writes each geometric cocharacter as the extension of a cocharacter over $E$. Given an absolute Galois element, choose an element of $W$ inducing the same action on $E$. Equivariance of tower extension gives equality on the chosen cocharacter. Thus surjectivity on $E$ suffices to prove that the dual point is Galois fixed.

`projection` restricts a logarithm to cocharacters extended from $E$. It restricts the corresponding integral form in exactly the same way. This gives a `TorusLogarithm.PeriodProjection`, since the lattice map kills the differential and `LatticeExponential.period_apply` identifies the restricted integer with the complex value.

`duality` assumes evaluation on a pure tensor is the coefficient raised to the integer obtained by evaluating the form on the mapped cocharacter. Contracting the tensor gives the same power by integer scalar multiplication. With the prescribed phase on inflated coefficient cocycles, this constructs `TorusLogCup.KernelDuality`. For free lattices, `natural` applies its comparison theorem to obtain the canonical local Tate pairing on classes. The phase condition and the pure tensor formula for the given geometric map are inputs.
