# Detecting the support of a tame Levi product

`kpLeviUnitDiagonal d i a` puts $a$ in all coordinates of block $i$ and one elsewhere, using the coordinate bijection $d$. The diagonal commutator formula gives an internal support test for the tensor evaluation in `KPLeviTensorEvaluation`.

## Divisibility from unit tests

Let the ambient rank be $R=r+1>1$. Write $t$ for the uniformizer exponents, $S=\sum_l t_l$ and $A=S(2c+1)$. By multiplying `torusCommutatorPairing_mulSingle` over block $i$, the commutator pairing of the uniformizer diagonal with the block unit $a$ is

$$
 H\left(\varpi^{\sum_j(A-t_{d(i,j)})},a\right).
$$

Here $H$ is the Hilbert pairing or its inverse. With the residue characteristic prime to $n$, `hilbert_forall_unitGroup_eq_one_iff` detects divisibility of the exponent by $n$. If all these commutators are trivial, summing over the blocks gives $n\mid (R(1+2c)-1)S$. The ambient gcd condition of `KPMezoAssumptionOne` implies $n\mid S$. Substituting back proves $n\mid\sum_j t_{d(i,j)}$ for every block. This is `kpLeviUnitDiagonal_dvd`.

## Detection outside the cell

`KPLeviPresentation.HasBlockLifts` requires lifts of projected uniformizer diagonals satisfying these block divisibilities. It also requires lifts of the compact block scalars with ambient and block images in the levels, scalar projections in the blocks and weight one.

`HasBlockLifts.detectsOutside` uses these hypotheses and `Compatible` for the tame KP spherical model with genuine unramified character. Write $g=x e q$ by Iwasawa decomposition with upper unipotent lift $x$, uniformizer diagonal lift $e$ and level element $q$. If every unit test were trivial, the projected diagonal would lift by divisibility. The remaining kernel element lifts by the centre condition, so $g$ would belong to the cell. Outside the cell there is consequently a compact block scalar lift with nontrivial commutator against $e$. Faithfulness on the coefficient group makes its inverse a central element of nontrivial character.

Conjugate the scalar lift by a lift of $x$ in the common group. The block images remain unchanged because a scalar projection commutes with the split upper unipotents by equivariance of the splitting. The right translation is conjugated by $q$ and remains in the ambient level. This gives exactly `DetectsOutside`.
