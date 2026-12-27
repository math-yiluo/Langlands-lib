# Diagonal degree in original Levi coordinates

Fix a finite diagonal lift $U$ of a root induction, with global action
$\delta$, endoscopic data $(\rho,S)$ and original data $(\sigma,M)$.
Write $C$ for the integral cocharacter coinvariants of $\delta$.
The weight lattice fixed by $\delta$ equals the invariant Levi weight
lattice for $(\rho,S)$ and also that for $(\sigma,M)$.
Indeed the lift supplies an elliptic element. By `fixedWeights_eq_of_elliptic`
all fixed weights kill the $S$-coroots. Then `global_center` and
`leviWeights_eq_of_center_eq` identify these weights with the endoscopic
Levi weights (`weights_endoscopic`). The finite index comparison
`RootInduction.leviWeights_eq` yields `weights_original`.

`globalDegree` transports `ToralMonodromy.degree` along this equality
of weight lattices. Thus $[y]\in C$ maps to evaluation at $y$ on the
original invariant Levi weights, the same as `leviDegree` on $Y$.
This remains true starting with the class of $y$ for a local
decomposition group and applying `localToGlobal`. The degree on $C$ is
surjective and its kernel is the finite torsion subgroup. Lifting a class
to $Y$ preserves its degree, so `leviDegree` is surjective as well and
`zeroProject` maps its kernel onto the kernel in $C$. The classes of
coroots for any subset of $M$ generate a subgroup in that finite kernel,
since every original Levi weight annihilates them.

These statements use only the integral lattices of a finite lift.
