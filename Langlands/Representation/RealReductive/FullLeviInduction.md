# Restriction of normalized induction to the zero Levi

Let $P$ be a parabolic pair in $G$, $Q$ a pair in its full Levi $L_P$, and $T$ the pair `P.sliceParabolic Q` in the zero Levi $M_P$. For a Hilbert representation $\delta$ of $M_Q$ and a complex exponent $\eta$ on $\mathfrak a_Q$, write $\delta_0$ for transport to $M_T$ along `sliceParabolicZeroEquiv` and $\eta_0$ for restriction to $\mathfrak a_T$. The linear isometric equivalence `sliceInductionEquivalence` and its intertwining lemma identify

$$
\left.I_Q^{L_P}(\delta,\eta)\right|_{M_P}
\simeq I_T^{M_P}(\delta_0,\eta_0).
$$

Here both inductions are normalized. The result is internal to the compact realization of induction in `Induction` and `InductionContinuousVectors`. It applies to arbitrary complex exponents.

Every continuous real multiplicative character of $L_P$ squares to one on its compact subgroup. Consequently the maximal compact subgroups of $M_P$ and $L_P$ identify via inclusion, and uniqueness of Haar probability measure makes `sliceCompactEquiv` measure preserving. Pullback sends continuous covariant functions bijectively to continuous covariant functions, since the two inner zero Levis have the same elements of $G$.

To compare extensions of these functions, factor an element of $M_P$ into a compact element followed by the three factors for $T$. Under inclusion the zero Levi and nilradical factors belong to the corresponding groups for $Q$. The split factor has the same exponential in the ambient matrix algebra. The restricted exponent and the trace formula `sliceParabolic_rho` therefore give the same covariance multiplier, proving equality of the extensions on $M_P$.

The pullback isometry on $L^2$ restricts to the induced spaces by density of smooth vectors and closedness of the target space. Its image is closed and contains every continuous covariant vector, hence is the entire target. Equality of the extensions identifies compact translates for every element of $M_P$. Density then gives intertwining on the Hilbert spaces.
