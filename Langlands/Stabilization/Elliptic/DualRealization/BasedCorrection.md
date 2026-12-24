# Weyl correction of root-datum equivalences between pinnings

Let $p$ and $q$ be split pinnings (`SplitPinning`) of affine groups $G$ and $H$ over a field. Each carries a root datum with a chosen base.

## Main results

- `mem_support_iff_of_isPos`: an equivalence of root data that matches the positive roots of two bases also matches their simple roots. Simple roots are the positive roots that are not sums of two positive roots (`RootPairing.Base.mem_support_iff_positive_indecomposable`), and the weight map of an equivalence is additive.
- `exists_weyl_comp_based`: for every equivalence $f$ of the root data of $p$ and $q$, there is $w$ in the Weyl group of $q$ such that $w\circ f$ carries the base of $p$ onto the base of $q$. `TitsIndexIndependence.exists_reflection_comp_isPos` (with the full set of indices) gives an element of the reflection subgroup that matches positive roots. It lies in the Weyl group (`RootDatumWeylChambers.reflectionSubgroup_le`), and `mem_support_iff_of_isPos` then applies.
- `comp_eq_comp_of_weyl`: let $f$ be based, and let $\theta$, $\theta'$ be automorphisms of the root data of $p$ and $q$ that preserve the bases. If $f\theta=(w\theta')f$ for some Weyl element $w$ of $q$, then $f\theta=\theta' f$. Here $w=f\theta f^{-1}\theta'^{-1}$ preserves the base of $q$. A Weyl element that preserves a base is trivial (`SplitPinning.eq_one_of_weyl_of_based`), since the Weyl group acts simply transitively on bases.

These are the two standard facts used to make an isomorphism of root data based and Galois equivariant. The Weyl group acts transitively on bases, and only its identity element fixes a base.
