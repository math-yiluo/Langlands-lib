# Height coordinates inside a face

`ApartmentFaceFrameStatement` starts with apartment chambers for a twisted Levi $N$ of $X$, a twisted Levi chart $Q$ for $N$ in $Y$ and maps from a common split torus $T$. The map $s$ into $Y$ is maximal split and factors through $Q$ via the given map $t$ into $N$. The inclusion $j$ of $Y$ into $X$ carries $s$ to the ambient torus map. It represents the centralizer of a cocharacter $\zeta$ whose real vector comes from a point $z$ in the fixed central flat $a$ of $N$. Write $R$ for the apartment roots and $S$ for the positive set at $z$.

The statement gives a chamber frame for $Q$ with roots `leviRoots R S` on the same flat $a$, with the same full height map on $N(F)$ and the same fixed central projection. The height of a point of $N(F)$ is orthogonal to the face space exactly when its image in $Y(F)$ has zero twisted height. Some central point of $N(F)$ fixed by its twist maps to the center of $Y(F)$ and has height with positive set $S$.

This is a consequence of the apartment description of centralizers and the fixed character kernel test in `FixedCentralProjectionStatement`. The inner roots are those vanishing at $z$. An expanding scalar evaluated on the cocharacter gives the asserted direction, including when the positive set is empty. These conclusions provide the height data and frame needed to construct `RationalFaceCharts`.
