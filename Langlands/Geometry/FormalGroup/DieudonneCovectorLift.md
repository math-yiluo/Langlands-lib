# Lifting a primitive covector through Verschiebung

Let $A$ be a finite-dimensional commutative and cocommutative bialgebra over a perfect field $k$ of prime characteristic $p$. Assume that the augmentation ideal of the convolution dual $D$ consists of nilpotents. The theorem `exists_verschiebung_preimage` gives a sufficient criterion for a primitive Witt covector $x$ on $A$ to have a primitive preimage under Verschiebung. Its initial coordinate must belong to the image of the coordinate Verschiebung $V_A$. Necessity also follows from `verschiebung_coeff_eq_coordinateVerschiebung`.

The proof derives the criterion from the cyclic calculation in `DieudonneCovectorCoordinateRecursion` and the splitting result in `AugmentationCocycle`. Write $z$ for `zeroLift`, obtained by inserting an initial zero before the entries of $x$. Then $Vz=x$. With $[d]_0$ denoting a covector supported in entry zero, define $d$ by
$$\iota_1 z+\iota_2 z=\Delta z+[d]_0.$$
This is possible since the discrepancy is killed by Verschiebung. Here $\iota_1,\iota_2$ are the tensor inclusions.

Pairing $d$ against $\xi\otimes\eta$ defines `liftCocycle` on $D$. On algebra-valued points the discrepancy is the sum of the two evaluations of $z$ minus its evaluation on the convolution product. Thus associativity gives the cocycle identity on points. Apply this to the three inclusions in the triple tensor product and pair with a decomposable triple of functionals. Commutativity and evaluation at the identity give symmetry and normalization.

For $\xi(1)=0$, `tensorPair_pow_of_defect` computes the pairing against $\xi^{p-1}\otimes\xi$ as $\xi(x_0)^p$. If $x_0=V_A(a)$ this is $\xi^p(a)$ and hence vanishes when $\xi^p=0$. Such $\xi$ automatically kill $1$. The theorem `exists_coboundary` therefore gives a linear correction on $D$. By biduality it comes from $b\in A$, and tensor duality gives $\Delta b=\iota_1 b+\iota_2 b+d$. Now $z+[b]_0$ is primitive and still has Verschiebung $x$.
