# Support grades at the inducing rank

`StarSupportGradesStatement` assembles the inducing-rank calculation used for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167. It keeps the possible change in the residual label at the reflected term.

Fix a table parabolic $L$ with linear rank $n$ attached to $\rho$, and automorphisms $a,b$ of its linear and residual groups. The predicate `TableJacquetData.SupportPositions` concerns the group geometry. It requires an ordered double coset filtration with distinct positions for the identity and a representative satisfying `TableLevi.Outside` whose action on the Levi is $(a,b)$. If a lower rank-$n$ parabolic exists, there must be a third distinct position with `TableLevi.Middle` data for a selected such parabolic. All remaining positions satisfy `ProjectsAt` and `CutsBlock`.

Suppose the upper group is σ-compact, the linear group is a topological group, `L.InductionTopology` holds, and each compact subset of the radical is contained in a compact subgroup. Assume the inducing linear factor $Y=D.\mathrm{seg}(\rho,d)$ is supercuspidal, and the pullbacks of $Y$ and the residual model $\tau$ by $a$ and $b$ are equivalent to $R$ and the model $\theta$, respectively.

Then `StarGeometricProjection.InducedGrades` holds. The normalized Jacquet module of the induction has a filtration whose two outside grades are $Y\boxtimes\tau$ and $R\boxtimes\theta$. When present the exchange grade is the middle induction of the lower normalized Jacquet module. Every other grade vanishes. The two outside positions stay distinct even if their representations are equivalent.
