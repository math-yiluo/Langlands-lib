# Galois action on the geometric twisted centre

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4, the action on $Z(\widetilde G)$ uses transport between pinned pairs. `CentreGaloisStatement` describes that action in a single pinning $p$ of $G_k$, with $k/F$ an algebraically closed extension. The group scheme over $F$ is affine and locally of finite type. A choice of rational origin gives left coordinates with twist $\alpha$ over $F$, whose base change is denoted by $\beta$.

`IsCorrection p σ v` means that $\operatorname{Int}(v)\circ\sigma$ carries $p$ to itself semilinearly. Here $v$ is a geometric group point. Only its inner action on pinnings is needed, so this formulation requires no lift to a simply connected cover. Every $F$-automorphism $\sigma$ of $k$ admits a correction. If $v,w$ correct $\sigma,\tau$ respectively, then $v\sigma(w)$ corrects $\sigma\tau$.

There is a unique homomorphism from $\operatorname{Aut}_F(k)$ to the permutations of `GeometricCentre p α` satisfying `ActsOnCentre`. For every correction $v$, the permutation at $\sigma$ takes the class of a pinning-preserving origin $x$ to the class represented by
$$
v\,\sigma(x)\,\beta(v)^{-1}.
$$
The quotient is by twisted conjugation by central points. The assertion concerns the action on this set and does not require it to have fixed points.
