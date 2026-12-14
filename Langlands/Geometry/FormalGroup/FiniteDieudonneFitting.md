# Fitting decomposition for finite Dieudonné modules

`OperatorSplit` records two intertwiners into a finite Dieudonné module whose sum gives a linear isomorphism from the product. Frobenius acts nilpotently on the first summand and Verschiebung acts nilpotently on the second.

The proof of `fitting` uses the ordinary Fitting argument on semilinear Verschiebung. Finite length stabilizes both the ascending kernels and the descending images. Choose a common index $n$ sufficiently large that $p^n$ kills the module. Equality of kernels at $n$ and $2n$ shows disjointness. Equality of images at those two indices expresses any element as a sum of an image element and a kernel element. The two operators commute, so they restrict to each summand. On the image of $V^n$, the identity $F^nV^n=p^n$ gives the required vanishing.

The splitting transports along isomorphisms of its summands. Witt module lengths add by the product formula. Restriction gives a bijection of covector-valued points with pairs of points of the summands over each test algebra. Its inverse sums the two covector-valued maps after applying the inverse linear isomorphism.
