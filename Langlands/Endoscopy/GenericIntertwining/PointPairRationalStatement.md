# Rational compact integrals on rational point groups

`PointPairRationalStatement` gives an initial rational family for a pair of parabolics with a common Levi. It is a consequence of the point-group form of Waldspurger IV.1.1 in `Langlands.Plancherel.ConditionalParabolicIntertwiningStatement`. The intended application is the unnormalized same-Levi step in the p-adic treatment of AGIKMS v3, Proposition 1.7.2 and Appendix A.6. Archimedean operators require separate treatment.

## Hypotheses

Let $G$ be a connected reductive group scheme over a nonarchimedean local field $F$. Its group of rational points carries the rational point topology, with the displayed local compactness, nonarchimedean and Hausdorff assumptions. Use the structural data of the Plancherel statement.

* The two parabolic root presentations share a Levi via equal composites into $G$ and have the same split component data. The Levi is affine and locally of finite type, and a finite enumeration of the indicated relative Weyl group is supplied. The geometric unipotent radicals are specified, including that of the parabolic represented by the negative of the second cocharacter.
* On rational points write $P=MU$ and $P'=MU'$ for the two specified semidirect decompositions. Both parabolics and both radicals are closed, the Levi projections are continuous, and a common compact open subgroup $K$ gives $G(F)=PK=P'K$.
* Use Borel structures on $U'$, $U\cap U'$ and the left quotient $(U\cap U')\backslash U'$. The two subgroup measures are regular right invariant Haar measures. A compatible quotient measure is given in the sense of `QuotientIntegration.IsCompatible`.
* The smooth complex representation $\pi$ of the Levi point subgroup is admissible and of finite length.

## Conclusion

In the Weyl quotient presentation at representative $1$, there is a Borel structure and a nonzero right invariant measure finite on compact sets with `LeviParabolic.RationalOnCompact`. The latter uses `parabolicLeviRationalNormCharacters` of the first presentation. It requires a nonempty open set of unramified characters and **fixed** subspaces of functions on $K$ on which the integral operators have a rational description with a common denominator. For each parameter, a genuine intertwiner of the twisted normalized inductions realizes the smooth weak integral at every section and point. Its compact restrictions are the given rational maps. The statement allows an existential choice of the measure in this presentation.

Identifying specific matrix groups, their parabolics and their height kernels with this scheme-theoretic data is a further step. The statement does not cover disconnected groups such as the full even orthogonal group, or assert the normalized cocycle.
