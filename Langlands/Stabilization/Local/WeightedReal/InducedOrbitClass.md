# The invariant measure class in real parabolic induction

`InducedOrbitClassStatement` refines the real unweighted limit (6.6) used by Arthur, *The local behaviour of weighted orbital integrals*, pp. 255–256, in the proof of Corollary 6.2. It addresses one real group, with an arbitrary Levi element $p$, in the coordinates of `InductionLimitStatement`.

Use a parabolic with unipotent radical $U$, radical inclusion $i$ and Levi inclusion $j$. Assume the nonzero restricted root spaces for the central perturbations span $\operatorname{Lie}U$, the Levi quotient measure satisfies the Weil formula and has orbital image finite on compact sets, and the ambient Haar measure is given by the indicated Levi, radical and compact coordinates. The regular orbital integrals with the discriminant factor are eventually absolutely integrable for each real continuous compactly supported test and tend to its integral against a nonzero regular invariant measure $dm$. This measure is the pushforward of the Levi orbital image times radical and compact Haar measures under `inductionPoint` at the identity translation, multiplied by
$$
D_M(p)^{1/2}\,|\det d\alpha|^{1/2}\,|\det d\alpha_0|^{-1}.
$$
Here $D_M(p)^{1/2}$ denotes `realDiscriminantRoot`, $\alpha$ is the adjoint action of the twisted point $j(p)z$ on $U$, and $\alpha_0$ is the corresponding action of the origin $z$.

Put $S(u)=j(p)i(u)z$. Finitely many twisted orbits through points $S(v_l)$ carry $dm$. Each listed orbit has nonzero measure, and every regular function on $U$ vanishing on the preimage of that orbit vanishes on all of $U(\mathbb R)$. For a measurable set $E$, the equality $dm(E)=0$ is equivalent to Haar-nullity of the preimage of $E$ under every map $g\mapsto g^{-1} S(v_l)\theta(g)$ on the list. This describes the invariant measure class without requiring a choice of separate orbital measure normalizations.

The refinement uses the finite cover of a stable unipotent slice. Among finitely many classes one can discard the classes whose slice preimages lie in the zero set of a regular function nonzero at some real point. Such preimages are Haar null in $U(\mathbb R)$. This argument supplies the orbit cover needed by the measure comparison in `InducedMeasureClassStatement`. It concerns the unweighted limit, leaving the comparison with weighted densities to the coordinate analysis.
