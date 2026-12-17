# Principal triples and the grade of the Kostant section

Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1), §3.2 and the proof of Lemma 5.5.1, use an affine Kostant section through the Killing dual of the sum of the simple functionals. This module relates their section to the matrix bound used for the twisted splitting calculation in type D. In the notation of §3.2, the leading element of the section here is the **lowering** element $f$, so the triple with this element first is $(f,-h,e)$.

For $m>0$ let $f$ be `EllipticKilling.nilpotent m`, the sum of the negative simple vectors divided by $4m$. The diagonal $h$ is twice the grade, with entries $2m,2(m-1),\ldots,2,0$ on the first half in chamber order and their negatives on the second. `RealEllipticTripleStatement` asserts existence of $e$ with

$$
[e,f]=h,\qquad [h,e]=2e,\qquad [h,f]=-2f,\qquad h\ne 0,
$$

such that $e$ and $f$ both have real entries and are fixed by exchanging the two last axes. These two symmetries imply fixedness under the quasi-split conjugation (`Fixed.quasi`). This file states the existence result. Its origin is the expansion of $h$ in the simple coroots. At a difference between successive ordinary indices the coefficient is the sum of the entries on the first half up through the earlier index. At each of the two fork roots the coefficient is $m(m+1)/2$. The corresponding positive root vectors weighted by these coefficients and multiplied by $4m$ give the expected raising element. The fork coefficients coincide even for $m=1$, where only those two roots occur.

The remaining results are proved for a given such triple. `Slice E Z` means $[e,Z-f]=0$. To prove `Principal.bound`, split an element commuting with $e$ into components of grade $d$. The bracket with $e$ raises grade by one, so each component still commutes with $e$. Each nonzero component is then a highest-weight vector of weight $2d$ in the adjoint module. Mathlib's `IsSl2Triple.HasPrimitiveVectorWith.exists_nat` forces $2d$ to be a natural number. Thus the displacement of any point of the slice has no entries of negative grade. `Principal.sectionData` applies the two Killing dual calculations to this bound under the vector trace identity, the differential and chamber assumptions, and fixedness of the point under the specified real and diagram maps.

`Principal.diagram` proves that the diagram permutation preserves the slice. If some translate of a point $Z$ is diagram-fixed, equivariance makes the diagram image of $Z$ a translate of $Z$. Assuming uniqueness of the point of its orbit in this slice, `Principal.fixed` therefore gives diagram fixedness of $Z$. Neither orbit intersection nor uniqueness is proved by this argument.
