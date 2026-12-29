# Transport of the completed parameter and the ordinary comparison

`Langlands.Ngo.ordinarySingleCount` proves [OrdinarySingleCountStatement](OrdinarySingleCount.md), a reduction of the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 1.11.1, printed pp. 21–22, with the mass normalization of Proposition 8.2.5, p. 144. The proof first establishes `OrdinaryPair.completedParameter_unique` for any two identifications of the separable closures.

Write $K$ for the orbit's separable closure and $K'$ for the one used in forming the unramified completion. For an isomorphism $e:K\to K'$ over the local field, extend cocharacters along $\operatorname{Spec} e$ using the tower isomorphism. First check that this construction along an automorphism gives Galois transport. Test the two cocharacters on points and project to the original group. The tower projection formula and the descent formula both give the original cocharacter at the same unit. The projection determines a point of the base change over the given test scheme.

By transitivity of cocharacter extension, replacing $e$ by $f$ changes the extended cocharacter by the action of $f\circ e^{-1}$. A fixed dual point on $K'$ takes equal values on the two extensions. For a splitting witness $E$ in `InClosure`, the same tower transitivity identifies extension from $E$ through $K$ with extension directly to $K'$. Both extensions from $E$ are bijective because the torus splits there. Hence direct extension from $K$ is surjective, and the equality in `SameFiniteParameter` gives the pullback formula on every cocharacter of $K$ along every identification.

The original parameter on $K$ is unique by [ordinaryParameter](OrdinaryParameterProof.md). Thus two completed parameters have identical pullbacks along a common surjective extension, even when their finite splitting witnesses differ. Existence for each identification now gives a common singleton. Finally [ordinaryMassCriterion](OrdinaryMassCriterionProof.md) supplies the matching tori, Frobenius, indices, fibres and positivity assertions. Write $U,V$ for the two integral subgroups in the ambient torus and $C=U\cap V$. Let $q$ be the size of the residue field, $r$ the resultant exponent and $A,B$ the completed coset fibres on the ambient and endoscopic sides, respectively. Choose one identification of the closures. The universal test at that identification implies the following test at the common point $\xi$ because $\xi$ satisfies the predicate there.

$$
[V:C]\,\#_{\xi^{-1}} A = q^r [U:C]\,\# B.
$$

Conversely, substitution of $\xi$ for any completed parameter recovers the universal test. The inverse in the weight comes from `CosetFibre.weighted`. This equivalence still assumes smooth centralizer models with connected special fibres, the two integral conjugation conditions and finiteness of the twisted skeletons. It leaves the numerical identity to be proved.
