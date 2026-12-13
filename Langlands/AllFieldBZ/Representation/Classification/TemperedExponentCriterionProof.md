# Proof of the weak Jacquet criterion for analytic temperedness

`Langlands.AllFieldBZ.Classification.glTemperedExponentCriterion` proves `GLTemperedExponentCriterionStatement` for positive rank over a nonarchimedean local field. The representation is complex and admissible, with a prescribed unitary scalar action. The field and representation space lie in universe zero. Reducible representations are included.

## From integrability to the weak inequalities

`WeakBlock.necessity` tests each generalized Jacquet character at an individual weakly contracting tuple. A suitable smooth coefficient is geometric along its powers. The inverse modulus in `WeakBlock.volume` cancels the normalization when the integrability exponent tends to two. The argument, including equality of neighboring absolute values, is detailed in `WeakBlockNecessity` and `WeakBlockCell`.

## From the weak inequalities to integrability

`central` constructs a unitary character of the full center. In positive rank the scalar map to the center is bijective. On a nonzero representation the transported character has open kernel by smoothness applied to a nonzero vector. On a subsingleton space the trivial character acts as required. This adapts the central character argument of `Langlands.Representation.Classification.TemperedExponentEdgeProof`.

Fix any Borel Haar measure on the central quotient and a coefficient from a smooth dual vector and a vector of the representation. `WeakBlockSpectrum` bounds compressed eigenvalues, `WeakBlockChamber` converts the bounds to decay on the dominant lattice and `WeakBlockCover` supplies the countable cover $E_m$. Put $P=2+\varepsilon$ for $\varepsilon>0$, $\eta=\varepsilon/(4P)$ and $s_i=w_i^{1/2-\eta}$ for the generator moduli $0<w_i<1$. Then $s_i>\sqrt{w_i}$, so `WeakBlock.estimates` gives an upper bound $C\prod_i s_i^{m_i}$ for the coefficient norm on $E_m$ and a measure bound $A(\prod_i w_i^{m_i})^{-1}$ there, with finite constants.

`WeakBlock.sufficiency` multiplies the $P$-th power of the first bound by the second. The geometric rates become

$$
s_i^P w_i^{-1}=w_i^{(1/2-\eta)P-1}=w_i^{\varepsilon/4}<1.
$$

`finiteNatLatticeENNRealSummability` with polynomial exponent zero gives a finite sum. The descended coefficient norm is almost everywhere strongly measurable by smoothness. Thus `countableCellLpUpper` yields membership in $L^P$. The summation adapts `Langlands.Representation.Classification.ProductLeviTemperedSufficiencyProof` to the principal subgroup cover of a single general linear group. The proof uses neither preservation under normalized products nor a classification of tempered representations.
