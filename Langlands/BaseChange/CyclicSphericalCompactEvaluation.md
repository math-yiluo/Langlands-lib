# Spherical compact trace and its surviving Levi

This is the alternating-sum step of the calculation in Waldspurger VIII.2–3, applied to arbitrary spherical tests. `HasTensorFormula` describes a distribution on a block Levi by its values on spherical tensors homogeneous in each determinant order. The formula includes both the obtuse cutoff and the restriction to blocks of size equal to the cycle length.

`compactEvaluation` obtains irreducibility from the centered cyclic Steinberg properties and the order of the uniformizer parameter. The normalized Jacquet representations have finite length, so their twisted characters exist by the finite-length character theorem. The compact Jacquet trace formula now applies. The character is trivial on determinants of the maximal compact subgroup, so `constantTerm_eq` identifies the weighted constant term with the ordinary normalized one.

Each signed summand uses a distribution satisfying `HasTensorFormula` by `jacquetTensor`. To see that the vanishing criterion applies to the whole constant term, `collapse` uses `transferConstantTerm` with a degree-one homomorphism and a zero comparison distribution. For every other shape the homogeneous tensor values vanish, since the total rank forces exactly $d+1$ blocks if all sizes equal the cycle length. The sum thus reduces to that one shape, whose $d$ cuts give the sign $(-1)^d$.

## Comparison of the surviving terms

`transferSurvivor` compares these two Levi distributions on normalized constant terms. It suffices to compare homogeneous tensors by `transferConstantTerm`. A determinant order indivisible by $r$ forces a zero image in the corresponding block. The evaluation over the base field vanishes too by `rowEval_transfer`. Otherwise write the orders as $r k_i$. As in `CyclicJacquetOrderSliceScaling`, the mean slope is unchanged and the centered partial sums are multiplied by $r>0$, preserving the obtuse inequalities. The block sizes divided by the cycle lengths are all one, so the shifts agree. The residue cardinalities satisfy $q_E=q_F^r$, giving identical factors for the orders $k_i$ and $rk_i$. The remaining row evaluations match by the Satake character comparison.

## Slices and products

`transferSlice` evaluates the finite determinant decomposition at a point of order $t$. Only order $rt$ can contribute to the image. Off the slice, the support lemma directly gives zero. `slopeSlice` identifies the prescribed cutoff with the single-slope cutoff after projection to the required determinant order. These arguments work for any integer numerator.

`CenteredTrace` records the column normalization on a centered Steinberg product. `centeredEvaluation` identifies the column subgroup via the quotient of the coordinate index by $r$ and the measure via its compact normalization. `centeredTransfer` applies the surviving-term comparison to the two slices for a part of size $j$. For slope $a/e$, the determinant orders in ranks $rej$ and $ej$ are $raj$ and $aj$. Both compact trace signs are $(-1)^{ej-1}$.

`HasCenteredFactors` records a value on a normalized constant term with a product of such traces on tensors, one per part of a shape. `transferFactors` writes the positive block ranks as successors with a common index type. It then uses `transferConstantTerm` and the single-block result in each factor.

This argument is an internal step in the spherical trace computation of J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), VIII.2–3, printed pp. 892–894. The comparison is used in `CyclicInductionSphericalSlopeTrace`.
