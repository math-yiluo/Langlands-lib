# The product description of the stack kernel on affine tests

`Langlands.Ngo.Hitchin.picardDiscAffineReductionStatement` proves [PicardDiscAffineReductionStatement](PicardDiscAffine.md). The mathematical source of the product description is B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.8.2(3) and §4.9.1. The proof here constructs the map by restriction and uses gluing to prove bijectivity.

Let $Y=X_\Omega$ be the geometric curve and $j:J\to H$ the map of smooth affine commutative group schemes. It is an isomorphism over the open $V$ whose complement is indexed by $S$. For the specified discs $d_x$ and presentations by $Q_x$, the equivalence on any $\Omega$-algebra $A$ takes the form

$$
\beta_A:\pi_0\bigl(\text{groupoid of kernel pairs on }Y_A\bigr)
\;\simeq\;\operatorname{Hom}_\Omega\!\left(\operatorname{Spec} A,\prod_{x\in S}Q_x\right).
$$

Here $\pi_0$ means isomorphism classes. A kernel pair is a $J$-torsor with an equivariant map to $H$ for translation through $j$, all pulled back to $Y_A$. The result assumes the local presentations as in the statement and imposes no additional finiteness condition on the $Q_x$.

## Constructing the coordinates

Smoothness of relative dimension one and separatedness pass to $Y$. The comparison of marked points and discs in [KernelGluingGlobal](KernelGluingGlobal.md) gives `puncturedIso_all` for every test algebra. Restrict the pair to each disc using `FormalDisc.familyMap`. On the puncture the equivariant map is an isomorphism, so there is a unique frame mapping to the unit. Its framed class is killed by extension of structure group. The presentation at $x$ therefore specifies a unique $A$-point of $Q_x$ by [KernelGluingValue](KernelGluingValue.md).

`tuple` sends a global class to these points. It descends to the quotient because restriction preserves isomorphisms and the frames are canonical. `tuple_reduction` uses `incl_value` and `isDiscReduction_restrict` to identify each coordinate under the given inclusion with the local reduction of the original pair.

## Bijectivity

By `value_eq_iff`, equal coordinates give isomorphisms on the corresponding discs. `iso_of_restrict` from [KernelGluingRestriction](KernelGluingRestriction.md) gives an isomorphism of global pairs. Conversely, for a tuple of points, choose pairs realizing each point by `value_surjective`. Then `exists_restrict` glues them to a global pair whose restrictions are isomorphic to the chosen pairs. These two arguments prove `tuple_bijective`. The gluing uses uniqueness of arrows where the comparison is invertible, so the inverse on classes requires no choice of compatible trivializations as additional input.

## Naturality and products

`tuple_map_mk` uses `picardKernel_map_mk` and `value_map` on representatives. Full faithfulness of `algSpec` expresses any test morphism as the spectrum of an algebra map. Quotient induction then gives `tuple_natural` on all classes. For `tuple_product`, each coordinate satisfies `value_mul` for the given `IsKernelProduct` witness.

Finally `assemble` composes the bijection to tuples with the inverse of `piPointsEquiv`. Its projection formula gives the stated disc condition. Compatibility of the product projections with precomposition gives naturality, and the multiplicativity of `piPointsEquiv` gives the product equality. The lemmas `product_natural`, `product_mul` and `product_reduction` apply these facts to the same family of equivalences $\beta$.
