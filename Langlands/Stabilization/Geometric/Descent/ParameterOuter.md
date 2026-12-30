# Counting outer automorphisms in the descendant

Arthur, *A stable trace formula II. Global descent formulas*, §3, Proposition 3.1(iii), pp. 40–41, computes $o_y$ by fixed cosets. In this module the ambient group for the calculation plays the role of $G_d^*$. Take a connected reductive group with a dual model, a maximal torus, and a `GaloisEllipticTriple` realized on it. Its extension datum has outer group `A.D.Out`.

## Representatives

`Realizes.normalizer` proves that every outer class has a representative normalizing the specified torus. The triple provides algebraicity and connectedness for its endoscopic dual group. Inside this group the torus is self-centralizing by the ambient dual embedding. Diagonalization in the dual model and a basis of the cocharacter lattice make the torus and its conjugate by the given automorphism maximal matrix tori. Apply `matrixMaximalTorusConjugacy` in the endoscopic dual group. Left multiplication by the resulting element puts the automorphism in the normalizer and leaves its outer class unchanged.

## The quotient

`FullWeyl` asks that the acting transformations admit matrix representatives and cover the torus normalizer in the dual group. `WeylData.Models` assumes this presentation, the given realization, and equality of the connected Weyl subgroup with the transformations represented in the endoscopic dual. These are the hypotheses of the count. No finite cardinality or prescribed order enters them.

For a represented $w$, `aut_iff` uses `Realizes.iso_iff` with equal source and target. The central shift and the condition $w^{-1}\sigma(w)\in W'_d$ are necessary and sufficient for an automorphism. Conjugation of the dual group proves that $w$ normalizes $W'_d$. Thus the automorphisms in torus coordinates are precisely the representatives of the fixed cosets in the parameter stabilizer modulo the dual centre.

`Models.outer` maps a representative to the class of a matrix lift. The lift is immaterial because the quotient of two lifts represents the identity. The kernel is `neutral` by `Realizes.outKernel_iff` and `Realizes.inner_iff`. The normalizer result gives surjectivity. The first isomorphism theorem yields `outerEquiv` on cosets and `Models.order` gives the claimed cardinality. The stabilizer of the stable class in the other outer group, which gives $o_x$, requires a separate comparison.
