# Spherical weights in the trace on a linear cuspidal summand

`kpLinearHilbertHecke` integrates an outside spherical test against an isometric group action with continuous local orbits on a complex Hilbert space. It uses `sphericalHaar` and the test function of the given corner element. The action may be restricted along any family of homomorphisms from the local groups.

Let $S$ be a cuspidal operator realization trivial on the split centre. Assume at each outside place that the intertwiners from its full local restriction to the Hilbert space separate bounded operators in the sense of `OccurrencesSeparate`. Suppose that a bounded operator $T$ satisfies $Y_v(1)T=T$ for the integrated local tests $Y_v$. By `kpLinearHilbertHecke_one_mul` this holds if the range of $T$ is fixed by the local integral subgroups, since the unit is normalized averaging.

If $T$ is nonzero, every $Y_v(1)$ is nonzero. The integral operator on the image of each intertwiner agrees with the image of the algebraic Hecke action by `heckeOperator_occurrence`. Thus a zero fixed space in the algebraic representation would make $Y_v(1)$ vanish on all such images and hence everywhere. `kpLinearSupport_of_hilbert` applies the resulting fixed-vector criterion at all outside places.

By `kpLinearHeckeAction_apply`, on that support each spherical test acts on the algebraic fixed space by the character $\chi_v$ at the parameter of $S$. Right invariance lets us first apply the spherical unit. Transferring along all intertwiners and using separation now gives $Y_v(f)=\chi_v(f)Y_v(1)$. Consequently $Y_v(f)T=\chi_v(f)T$, an identity also valid when $T=0$.

`kpLinearHilbertHecke_trace` iterates this identity along a list enumerating the finite test set and applies `operatorTrace_smul_any`. Its result is the chosen-basis trace of $T$ times the finite product of the evaluations from `KPSphericalWordTests`. This is a formula on one summand. It does not assert trace class, basis independence, or convergence of a sum over summands.
