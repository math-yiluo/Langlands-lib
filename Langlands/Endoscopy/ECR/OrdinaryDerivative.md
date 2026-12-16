# The ordinary class underlying the symmetric derivative

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2, define the twisted derivative by selection on a symmetric normalized Jacquet module. The order-one case of Corollary C.4.2 uses ordinary restriction to determine the answer up to sign. This module isolates the ordinary calculation sufficient for that conclusion.

Let $E$ be a $p$-adic field with continuous involutive field automorphism $\sigma$ over the base, and let $\tau$ be irreducible admissible on $\mathrm{GL}_d(E)$ with $d>0$. The selected outer representation is
$$
\Omega=\tau\boxtimes(\tau^\vee\circ\sigma)
$$
where the dual is smooth and $\sigma$ acts entrywise. `dualOuter_properties` transports irreducibility and admissibility from the pinned model by the equivalence provided by Gelfand–Kazhdan.

`ordinaryDerivative` composes `jacquetK0` with `OrdinarySelection.project` at $\Omega$. It is an integral linear map from the exact classes in rank $d+m+d$ to those in rank $m$. On a finite-length representation, `ordinaryDerivative_expansion` gives a finite expansion of its normalized symmetric Jacquet class as a sum of irreducible admissible pairs. This uses admissibility and finite length of the actual Jacquet representation. For any such expansion, `ordinaryDerivative_sum` gives the sum of the middle classes over indices whose outer representation is equivalent to $\Omega$.

`outerCount_eq` and `middleCount_eq` evaluate the ordinary character tests as the complex images of the length and the prescribed irreducible multiplicity on this class. They follow by the character-to-class comparison, the computation of the Jacquet map on generators, and the count identities of `SelectionExpansion`. In particular, if the ordinary derivative is zero, the twisted derivative vanishes by the outer count criterion. If it is a single irreducible admissible class with a chosen twisted extension, both relevant counts are one, so `derivative_of_ordinary_simple` gives the corresponding twisted character up to sign. The class identity and the choice of extension are hypotheses in the latter result. Determining the sign requires additional information.
