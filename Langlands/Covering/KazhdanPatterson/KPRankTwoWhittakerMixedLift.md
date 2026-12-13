# Mixed local arguments in the rank-two expansion

In the change of additive character for the finite Whittaker expression of
Kazhdan and Patterson, *Metaplectic forms*, §II.3, the archimedean change of
variables uses a compensating right translate. Write $t$ for local lifts of
the rational diagonal $\operatorname{diag}(a,1)$ and $y$ for a family lifting
the given torus argument. The mixed family has components $y_v$ at finite
places and $t_v^{-1}$ at infinite places. It is the product of two restrictions
of families in the restricted product. Multiplication on the left by $t$
cancels its infinite components, giving `kpRankTwoWhittakerFiniteArgument`.

The rank-two character scaling identity expresses the Whittaker coefficient
at this finite argument as the coefficient for the scaled character at the
mixed argument. When $y$ is trivial at infinity the mixed argument is the
image of $y$ times one fixed archimedean translate. The right translation
identity then moves the latter into the function. Disjoint supports imply
that this translate commutes with the finite local embeddings.
