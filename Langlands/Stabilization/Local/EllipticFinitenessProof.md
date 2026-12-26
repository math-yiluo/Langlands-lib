# Finiteness of bounded elliptic twisted torus parameters

`EllipticFiniteness.finiteness` proves `EllipticFiniteness.Statement`
by a direct treatment of the fibres in the argument following (1) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, printed pp. 1234–1236.

The global Weil group maps onto $\Gamma=\operatorname{Gal}(E/F)$ by
surjectivity at level $E$ and surjectivity of the relative Weil group
projection. Choose a positive period $m$ of the twist. For the complex
`TwistedTerms.terms`, `norm_lift` gives a fixed preimage of the $m$-th
power of the norm of every element of the second term. With
$n=|\Gamma|m>0$, `first_root`, `first_torsion` and `second_torsion`
give the requisite roots and finite torsion groups. Thus `finite_fibre`
applies to every restriction character that occurs.

The first conclusion of `SplittingFiniteness.finiteness` says that
only finitely many such characters occur on the bounded set. The
underlying cohomology classes lie in the union of the corresponding
finite fibres. Forgetting the condition that the restriction take
values in $\widehat U$ is injective on parameters, so the bounded set
itself is finite. This proves the assertion for torus parameters
without requiring a place with full decomposition group.
