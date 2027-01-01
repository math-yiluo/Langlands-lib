# Level finiteness for primitive twisted tempered pairs

`Generation.primitiveFiniteness` proves `Generation.PrimitiveFiniteness` from [InductionGenerationInputs](InductionGenerationInputs.md). Fix a source over a nonarchimedean local field of characteristic zero with admissible character, full lattice coordinates for its twisted height image, and a compact open subgroup $H$. Among primitive tempered pairs with a nonzero $H$-fixed vector there are only finitely many `twistClass` values. The class allows an imaginary phase through the twisted height and a nonzero scalar on the origin operator.

## Why a primitive pair has rigid support

Use `normalizedExponentAnalyticTempered` and the discrete series embedding theorem as in [PrimitiveReduction](PrimitiveReduction.md). Write $G$ for the ambient group, $P$ for the parabolic, $M$ for its Levi and $\sigma$ for the discrete inducing representation. The ordinary action $\pi$ of the pair embeds in $I_P^G\sigma$. That induction can be reducible, and primitivity allows an embedding as a proper constituent.

By uniqueness of discrete support, comparison of the pullback of $\pi$ with its character twist gives a twisted transport of the support. If rigidity fails, [PrimitiveLevi](PrimitiveLevi.md) takes a central cocharacter of $M$ fixed by all support symmetries whose ambient image is noncentral. Its centralizer gives a measured twisted Levi $L$ of smaller Lie dimension. The condition `Confines` records the inclusion of $M$, containment of all ordinary stabilizers in $L(F)$, and the twisted transport at the chosen Levi origin.

`Support.full_induction` proves that under these conditions the pair comes from a whole induction. The following two steps explain why this holds even for a proper constituent.

### Descending the ordinary representation

`exists_intermediate` realizes $M$ as a Levi in $L$ by lifting a defining cocharacter. Write $R$ for the corresponding induction of the transported discrete coefficient to $L$, and $I$ for induction from $L$ to $G$. Change of parabolic and induction in stages identify $I_P^G\sigma$ with $IR$.

[PrimitiveFullness](PrimitiveFullness.md) proves that $\operatorname{End}(R)\to\operatorname{End}(IR)$ is surjective. Frobenius reciprocity and restriction to the unitary Jacquet part reduce the upper bound on endomorphism length to a geometric lemma filtration. A nonzero map from a grade to $R$ forces its representative into $L(F)$ by discreteness, common constituent comparison and the ordinary stabilizer condition. Only the identity double coset can contribute. Its contribution is bounded by the length of $\operatorname{End}(R)$. Faithfulness and finite dimensionality turn this bound into surjectivity.

The injection of $\pi$ splits by semisimplicity. `Intermediate.constituent` lifts the resulting idempotent and splits it on $R$, giving a summand $\rho$ with $\pi\simeq I\rho$. Irreducibility reflects through induction. The normalized exponent condition and a positive invariant form restrict to $\rho$.

### Descending the twisting operator

Let $W$ denote the Levi character twist, $B$ the pullback by the Levi automorphism, and $V$ the ambient character twist. [PrimitiveTransport](PrimitiveTransport.md) gives
$$
 WR\simeq BR,\qquad I(W\rho)\simeq I(B\rho),\qquad VI\simeq IW
$$
where the last comparison is used objectwise. The first uses the twisted transport of the discrete support. The second uses the original twisting operator and the inner correction at the Levi origin.

In `reflect_transport`, put $J=W^{-1}B$ using the inverse character. Then $JR\simeq R$, so $J\rho$ is another summand of $R$. The comparisons give $VI\rho\simeq VI(J\rho)$. Cancel $V$ by twisting with the inverse ambient character. `FullAt.reflect` now lifts the isomorphism between inductions to $\rho\simeq J\rho$. Twisting back yields $W\rho\simeq B\rho$. Its underlying linear equivalence satisfies exactly the twisted covariance equation by `operator_of_iso`.

Thus `FullInduction.not_primitive` from [PrimitiveSeries](PrimitiveSeries.md) applies. It normalizes the operator, constructs the series at zero and uses Schur's lemma to compare the origin operators up to scalar. This contradicts primitivity and establishes rigidity.

## Counting at the given level

`primitiveFiniteness_of_full_induction` applies this rigidity argument within the finite standard family of parabolics. For each parabolic, compactness of the parabolic quotient and evaluation on finitely many double cosets give a common compact open level on $M(F)$. [PrimitiveLevel](PrimitiveLevel.md) uses rational discrete series orbit finiteness to leave finitely many unitary unramified orbits.

Within one orbit, [PrimitiveSupport](PrimitiveSupport.md) uses the ordinary and twisted central character equations. On a finite set of transported central cocharacters, equal tables of these equations make a ratio of two unramified characters constant on a subset permuted by the symmetries. Summing its cocharacters gives a fixed cocharacter. Rigidity forces its uniformizer value to be trivial when it lies in the kernel of the ambient twisted height. This bounds the possible ratios by roots of unity of bounded order. Passing to generators of the valuation image gives only finitely many restrictions of the unramified characters to that kernel.

On each fiber of the restriction map the character differences come from ambient imaginary phases by [PrimitivePhase](PrimitivePhase.md). After twisting, the pairs therefore occur in a single finite-length induction. Its finitely many composition factors and Schur's lemma leave finitely many classes, including the permitted scalar ambiguity. Taking the finite unions gives the stated result.
