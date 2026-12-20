# Product charts from intersections of radicals

Consider successive lifts $a,b$ and a composite representative $w=ba z$
with the central discrepancy of `LiftProduct`. Write $N_D,N_E,N_F$ for
the source, middle and final radicals and $H_a,H_b,H_w$ for the kernels
of the corresponding left quotients. This is a derived geometric
criterion for the measure comparison in AGIKMS v3, §§1.7 and 2.3.

## Choice of sections

The overlap is $L=N_E\cap b^{-1}N_F b$. Assume the group factorization
$N_E=H_a L$ (`Lift.FactorsThrough`). Thus every left coset modulo $H_a$
meets $L$. In the locally compact second-countable nonarchimedean setting,
the restriction of the projection to $L$ is open by `cosetProjection_restrict`.
Indeed the radicals are closed, hence so are the intersection subgroups,
and $L$ is σ-compact. Apply `CosetProjection.exists_section` to this
projection and to the full projection of $N_F$ modulo $H_b$.

For an open subgroup $K$ of the ambient group, choose the first section
$u$ in $L\cap b^{-1}Kb$ on the image $A$ of this subgroup (`firstPatch`),
and the second section $v$ in $N_F\cap K$ on its image $B$. Then
$(x,y)\mapsto [b u(x)b^{-1}v(y)]$ maps $A\times B$ onto the image $C$
of $N_F\cap K$ modulo $H_w$. To see surjectivity on this set, take
$n\in N_F\cap K$, let $y=[n]_{H_b}$, and use $b^{-1}n v(y)^{-1}b$
for the first class. This calculation works without requiring $b\in K$.

## The three prescribed measures

`LiftProduct.exists_measurePreserving` assumes in addition $H_w\le H_b$,
a Hausdorff ambient group, a final radical in which each compact set lies
in a compact subgroup, and locally finite right-invariant Borel measures
$\mu,\nu,\xi$ on the three quotients. If
$$
  0 < \xi(C) = \mu(A)\nu(B) < \infty,
$$
it produces continuous sections giving a measure-preserving product chart.
Indeed, closedness of $H_w$ lets us intersect compact subgroups of $N_F$
with $H_w$, giving the same compact containment property for the kernel.
Its Haar measure is thus right invariant by `PQCompositionHaarReduction`.
The quotient spaces are second countable, locally compact and Hausdorff,
so the needed regularity follows. The box criterion of `WeylProductChart`
now applies. Verifying the factorization, kernel inclusion and volume
equality for a given choice of root measures remains a separate calculation.
