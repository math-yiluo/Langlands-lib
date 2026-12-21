# Residues in the localization at the opposite root

For the root string in `VoganRankOneShift`, let $A$ be the coinduced sequence space, $F$ the lowering operator, $u$ its linear left inverse, and $p$ the counit. Write $B=A[F^{-1}]$ for `VectorLocalization`. Define `residue` on $B$ by
$$
R(x)=0,\qquad R(F^{-n-1}x)=p(u^n x)\quad (x\in A,\ n\ge 0).
$$
The identities $pF=0$ and $uF=1$ give compatibility with the transition maps. All results here assume a finite-dimensional ambient Lie algebra.

For finite-dimensional coefficients, let $j$ place a vector in the zeroth coordinate. The identity $Fu+jp=1$ reduces a fraction to a sum of a fraction of lower denominator degree and a pure `pole` $F^{-n-1}j(v)$. This gives `fraction_induction`. A pure pole has residue zero except at order one, where its residue is $v$.

The joint kernel of $R F^n$ for $n\ge 0$ is exactly the image of $A$. In `regular_of_vanish` the induction gives $Fz=y$ regular, then $Rz=0$ implies $py=0$, so $y$ is divisible by $F$ in $A$. Conversely `regular_vanish` follows from stability of $A$ under $F$. Finally `exists_residues` realizes every finitely supported sequence of residues. Realize the tail by induction, divide by $F$, then add a simple pole to correct the zeroth residue. These internal linear algebra arguments use the direct limit operations of `VoganVectorLocalization`.
