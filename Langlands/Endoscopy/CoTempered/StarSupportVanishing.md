# Vanishing on a proper block radical

`StarSupportVanishingStatement` treats the vanishing part of the support filtration calculation underlying the cuspidal specialization of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167.

Let $P=MU$ be a table parabolic of a σ-compact ambient group, with $M$ identified with $\mathrm{GL}_n(E)\times H'$. Assume `InductionTopology` and that every compact subset of $U$ lies in a compact subgroup. Fix an ordering of the double cosets as in `Geometric.OrderedDoubleCosets`. The filtration `TableLevi.supportSeries` is obtained by taking the images of the support steps of normalized induction in the normalized Jacquet module for the same parabolic. Its input is $Y\boxtimes\tau$, where $Y$ is supercuspidal and $\tau$ is a residual irreducible label.

For the representative $w$ at a given position, suppose the Levi projection preserves $P\cap wPw^{-1}$ (`ProjectsAt`). Suppose also that $M\cap w^{-1}Uw$ contains the image of $A\times\{1\}$, where $A$ is a conjugate of the unipotent radical of a proper general linear block parabolic (`CutsBlock`). Then the carrier of the grade at that position is a subsingleton. Which representatives meet these conditions depends on the geometry of the double cosets.
