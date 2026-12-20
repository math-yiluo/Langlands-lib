# Detecting finite cyclic coefficients with a compact operator

`InActionBicommutant` expresses commutation with all bounded intertwiners of a representation on a complex Hilbert space. `HasCompactBlockTest` concerns a family of representations $\pi_i$ on the same space. It asks for one nonzero compact symmetric operator $T$ with factorizations $T=C_i B_i$, where $B_i$ is in the bicommutant of $\pi_i$, $C_i$ commutes with $\pi_i$, and the $B_i$ commute pairwise.

For norm preserving actions, `HasCompactBlockTest.exists_finiteCoefficients` produces a single nonzero vector having `HasFiniteCyclicCoefficients` for every $\pi_i$. This internal criterion uses the compact spectral theorem and `EndomorphismBound.exists_common_eigenvector`.

* For a single action, let $S$ be a closed invariant subspace and $X$ a subspace preserved by all bounded intertwiners. Suppose $v$ belongs to their finite-dimensional intersection. In the coefficient $\langle\pi(g)v,Av\rangle$ for an intertwiner $A$, project $Av$ onto $S$. This leaves the coefficient unchanged and the projection belongs to $X$ because the projection operator intertwines. The resulting functions therefore belong to the image of $S\cap X$ under the coefficient map. This proves `HasFiniteCyclicCoefficients.of_joint_type`.
* If $Tv=av$ for $a\ne0$ and $B_i v=bv$, take $S=\ker(b C_i-aI)$ and $X=\ker(B_i-bI)$. Their intersection lies in the finite-dimensional $a$-eigenspace of $T$. The preceding argument gives `HasFiniteCyclicCoefficients.of_factor`.
* A nonzero compact symmetric operator has a nonzero eigenvalue. Its eigenspace is invariant under every $B_i$ because $B_i$ commutes with $C_i$. Select a common eigenvector for the restricted $B_i$ there and apply the single-action result at each index.
