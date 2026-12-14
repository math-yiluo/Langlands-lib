# Counting the first Cartan quotient in rank two

Let $q$ be the residue cardinality and $n$ the covering degree. For the coweight $b=(1,0)$ the integral Cartan stabilizer at exponent one consists of the matrices whose upper right entry vanishes modulo the maximal ideal. This follows by testing the valuations of the four entries after conjugation.

`rankTwoNeighbor` gives representatives of its left cosets. At $a$ in the residue field take an integral lift of the elementary upper transvection by $a$. At the extra point take the permutation interchanging the coordinates. To locate a matrix in this list, reduce its second column. A zero lower entry gives the permutation coset. Otherwise the ratio of upper to lower entry gives $a$. The same entry test proves disjointness. Hence the quotient has $q+1$ elements.

`rankTwo_cartanIndex` uses `relIndex_succ_smul` to pass to the stabilizer at $nb$. Since the degree of $b$ is one, its index is $q^{n-1}(q+1)$.

For a spherical model satisfying the recursion, with compact open integral lift and uniformizer of order one, `rankTwo_cartanSum` computes the sum for a lattice character $z$ with the prescribed scalar value. Take the normal core of the stabilizer. The sum over that finer quotient is the Cartan sum repeated with multiplicity equal to the relative index. After cancelling this multiplicity in `rankTwo_cartanMean`, the Cartan sum equals $q^n$ times the half modulus at the power diagonal times $z(e_0)+z(e_1)$. The square of this half modulus is $q^{-n}$ by `cartanFactor_sq`. Thus multiplying the sum by the half modulus gives the parameter sum.
