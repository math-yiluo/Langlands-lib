# A fixed level and one rational parabolic

`Support.finite_parabolic` takes an indexed family of irreducible tempered pairs visible at a common compact open subgroup $H$ of $G(F)$. Suppose each ordinary representation embeds in the normalized induction of some discrete series $\delta_i$ of the Levi $M$ of one given parabolic $P$. Assume `Support.Rigid` for each $\delta_i$. Then the pairs occupy only finitely many twist classes for any full lattice coordinates of the ambient twisted height. This allows different discrete series with unrelated central characters.

## Finding a level on the Levi

By `arbitraryParabolicQuotientCompact` the quotient $P(F)\backslash G(F)$ is compact. Choose finitely many representatives for the double cosets with $H$ on the right. In $P(F)$ intersect the kernel of the inducing half-modulus with the preimages of $H$ by conjugation $p\mapsto x^{-1}px$ for all representatives $x$. The preimage under the Levi inclusion is an open neighborhood of the identity. Choose a compact open subgroup $K$ inside it by van Dantzig's theorem.

An injection carries a nonzero $H$-fixed vector to a nonzero $H$-fixed section. `Induction.fixedEvaluation_injective` detects that section on at least one representative. There its value is fixed by the corresponding subgroup of $P(F)$ acting through the inducing representation. On the image of $K$ the half-modulus is trivial and the Levi projection recovers the original Levi element. This gives a nonzero $K$-fixed vector in each $\delta_i$.

## Comparing quotients and counting

Choose a split component and write $A$ for the image of its points in $M(F)$. `splitDiscreteClass` converts `Support.Discrete` into a class of discrete series defined using the quotient by $A$, with the supplied Haar measure. The theorem `compactSpace_center_quotient_splitComponent` gives compactness of $Z(M(F))/A$. Its proof uses `centerSplitComponentCompactness` for the scheme-center point quotient by $A$ and `rationalCenterComparison` for the continuous surjection onto $Z(M(F))/A$. The image $A$ is closed by `isClosed_range_splitComponent`. Thus `centralSubgroupCoefficientLpComparison` gives the required square integrability on $M(F)/A$ from that on $M(F)/Z(M(F))$.

Map each index to the unitary unramified orbit of this class. By the common level and `rationalDiscreteSeriesOrbitFiniteness` the map has finite range. Equality in the orbit quotient gives a unitary unramified character carrying one class to the other. Equality of smooth dual classes supplies the actual representation equivalence with that twist. Now `Support.finite_orbit` applies to each fiber and `Support.finite_by_fibers` combines them.
