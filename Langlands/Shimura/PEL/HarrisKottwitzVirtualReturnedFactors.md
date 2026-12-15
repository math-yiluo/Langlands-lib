# Frobenius and pairing factors in the regular commutant

For a matching norm let $w$ denote its norm conjugator, $P$ the virtual Frobenius, $s$ the scalar extension of the rational involution and $M$ the field generated over the center by the rational element $\gamma$. The structure `VirtualWitt.ReturnedFactors` records units in $J\otimes_{\mathbb Q}M$ which map to
\[
 P(w^{-1})w,\qquad w^{-1}s(w^{-1})
\]
under the scalar extension of the inclusion of $M$. These are the factors obtained on writing a vector as $xw^{-1}$ in the Frobenius and pairing formulas.

`ReturnedFactors.nonempty` constructs both units for a division algebra and regular rational element. The period identity gives $\gamma P^r(w^{-1})=w^{-1}$. Moving $P$ through this equality and using the period identity on $P(w^{-1})$ gives commutation of the first factor with $\gamma$. For the second, take the adjoint of the intertwining equation between the norm and $\gamma$, using equality of their similitude factors. The two commutations allow the regular centralizer description to be applied to units. Finally `ReturnedFactors.pair_fixed` transports the involution through the injective inclusion and uses $s^2=1$.

These are algebraic consequences of the norm conjugator and regular commutant descriptions used to compare the two determinants at the residue prime.
