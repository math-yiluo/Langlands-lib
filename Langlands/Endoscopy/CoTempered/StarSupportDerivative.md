# Derivative and induction from the geometry of the parabolic orbits

`StarSupportDerivativeStatement` is a criterion for the positive-exponent derivative calculation used in §7 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*. It is derived from the inducing-rank part of the calculation in Appendix C, Theorem C.1.1 and Remark C.1.2, with the derivative formalism of Definition C.2.1 and Lemma C.2.2, pp. 166–168.

Fix a table with its family and degree conditions `Tower` and the segment realization `SegAttached`. Let $n$ be the positive linear rank for $\rho$, let $d\ge 2$, and suppose `FiniteInduction` holds for this pair. The segment has exponent $(d-1)/2$. The reflecting automorphism $a$ of $\mathrm{GL}_n(E)$ applies a field automorphism continuous in both directions and then takes inverse transpose.

The predicate `TableJacquetData.SupportGeometry` requires the following conditions at rank $n$.

* Each table parabolic is closed, has continuous projection and compact quotient, and each compact subset of its radical is contained in a compact subgroup. Normalized Jacquet modules of the chosen irreducible models are admissible.
* Every residual group has an upper table parabolic with σ-compact ambient group and `SupportPositions` for $a$ and some continuous residual automorphism. These positions specify the two outside orbits, the possible block exchange and the proper block radicals at all other positions.

Given these hypotheses and a system of actual normalized Jacquet counts, let $F$ denote the operator at $(\rho,d)$. There exists an operator $I$ counting composition multiplicities of the actual normalized inductions at the same pair. It satisfies `CuspidalDerivative` with $F$. Thus
$$F(Iv)=I(Fv)+v,$$
and whenever $F$ is nonzero on a basis column $p$, there is a column $q$ occurring in $F(p)$ for which $p$ occurs in $I(q)$.
