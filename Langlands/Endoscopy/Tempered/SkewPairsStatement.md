# Paired coordinates in corank at most two

`Langlands.Endoscopy.Tempered.SkewPairsStatement` is the elementary
splitting of alternating planes needed for the differential of the
Pfaffian in the even orthogonal regular slice calculation. It contributes
to the geometric comparison of regular terms in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Let $A$ be a skew-symmetric matrix over a field of characteristic zero in
size $2m+2$, of rank at least $2m$. Label the coordinates by pairs using
a bijection from $(\mathrm{Option}(\mathrm{Fin}(m)))\times\{0,1\}$.
There is an invertible matrix $g$ such that $g^t A g$ is zero between
distinct pairs and has upper entry one in each of the $m$ pairs indexed
by `some`. The upper entry in the pair indexed by `none` is unrestricted.
