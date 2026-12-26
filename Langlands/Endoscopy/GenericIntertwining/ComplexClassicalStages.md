# Induction in stages for the complex classical principal series

A monotone integral labelling of the matrix coordinates gives an ordered flag. Fix a parabolic pair $P$ for this flag and a pair $B$ for the strictly increasing labels $2i-(N-1)$. In the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`, `flagInduction` realizes normalized induction from $B$ in two steps through $P$.

## The chamber condition

The inputs to `ParabolicPair.exists_zeroLeviParabolicInductionEquivalence` in `Langlands.Representation.RealReductive.ParabolicLeviRestrictionInduction` are verified directly.

* `splitPart_le_borel` shows that the split part of $P$ is contained in that of $B$. Every block diagonal matrix for the injective Borel labels is block diagonal for the labels of $P$. The centralizer condition in `FlagPair.mem_split_iff` gives the inclusion.

* `borel_root_nonneg` shows that each positive root $\alpha$ of $B$ takes a nonnegative value on the regular element of $P$. Take a nonzero entry $Y_{ij}$ of a root vector. Since $Y$ belongs to the Borel nilradical, `FlagPair.mem_nilradical_iff` implies $i<j$. Write $l$ for the labels of $P$ and $H=\operatorname{diag}(-l_i)$ for its regular element. Reading $HY-YH=\alpha(H)Y$ at $(i,j)$ and cancelling $Y_{ij}$ gives $\alpha(H)=l_j-l_i\geq 0$.

## Two normalized inductions

For a Hilbert coefficient $\sigma$ of the zero Levi of $B$ and a complex exponent $\nu$, put $Q =$ `P.pair.zeroLeviParabolic B.pair h` for the inclusion $h$ above. Inside the zero Levi of $P$, `flagLeviSeries` is normalized induction from $Q$ with the transported coefficient `zeroLeviParabolicCoefficient` and the restriction of $\nu$ to the split part of $Q$. `flagInduction` induces this representation along $P$ with the restriction of $\nu$ to the split part of $P$. The theorem `flagInduction_equivalent` takes the inverse of the Library's equivariant linear isometry from direct to iterated induction. This equivalence requires no unitarity condition on the character data.

## The classical groups

`bcCutPair` and `evenCutPair` use the labels `SplitBC.cutLabel` of the cuts, which are monotone by `cutLabel_monotone`. For the even special orthogonal group the `.sp` label function indexes the $2(m+1)$ coordinates. The flag itself is formed by `specialFlag` in the orthogonal group.

`bcCutInduction` and `evenCutInduction` apply the two inductions to the Borel coefficients and exponents of `ComplexClassicalPrincipalSeries`. The theorems `bcCutInduction_equivalent` and `evenCutInduction_equivalent` give unitary equivalence to the respective principal series for every cut. This construction uses the inner principal series on the zero Levi directly. It does not identify that space with a Hilbert tensor product of separately realized factors.

For unitary character data, `isBCParameter_bcCutInduction` and `isEvenParameter_evenCutInduction` now apply the parameter theorems of `ComplexClassicalLeviParameter` and `ComplexClassicalEvenLeviParameter`. Choose any general linear block homomorphisms conjugate to the diagonal maps of the corresponding character restrictions and a residual homomorphism conjugate in the residual dual group to the residual diagonal map. Their dual Levi image is a parameter of the iterated induction. The even orthogonal block formula uses $m+1-\mathrm{last}=m'+1$, including residual $\mathrm{SO}_2$.
