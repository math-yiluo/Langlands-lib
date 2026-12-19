# Computing a derived multiplicity by resolving the test

`ModuleRep.TestResolution T` is an exact augmented sequence of pair modules with a surjective augmentation to \(T\). Projectivity of the terms is imposed separately, relative to the universe in which coefficients are taken. This construction is internal to the calculation of compact types in cohomological induction.

`IsDerivedRightAdjointValue.test_resolution` concerns a module \(X\) representing the degree \(S\) derived right adjoint on \(C\). Suppose that \(U\) is a projective test on the target pair, and \(E\) is a resolution of its restriction with projective terms. Assume every space of arrows from \(E_k\) to \(C\) vanishes for \(k\ne S\). Then there exists a complex linear equivalence
\[
  \operatorname{Hom}(U,X)\simeq \operatorname{Hom}(E_S,C).
\]
Here each Hom consists of maps for the corresponding pair. The test and its resolution may be smaller than the injective resolution in the derived functor.

The proof first represents the space on the left by cocycles of maps from the restricted test to the injective resolution of \(C\), using projectivity and the termwise adjunction. `TestResolution.iterate` works at any intermediate surjection from \(E_m\) to a quotient \(Y\) with kernel the image of the next differential. For remaining degree \(n\) with \(m+n=S\), it proceeds by induction on \(n\).

* In positive degree the kernel of this surjection is the new test. Exactness makes the next term surject onto it and identifies the next kernel. `map_shift` transfers the representatives, using vanishing at \(m\) for the last shift.
* In degree zero `IsInjectiveResolution.map_zero` identifies the parameter space with maps from \(Y\) to \(C\). A linear retraction of the augmentation into the injective resolution recovers such a map from a cocycle. Injectivity gives equivariance and uniqueness, and zero boundaries give bijectivity. Every map from \(E_S\) to \(C\) factors through \(Y\), since its composite with the differential from \(E_{S+1}\) vanishes. Surjectivity of the quotient map gives uniqueness of this factorization.
