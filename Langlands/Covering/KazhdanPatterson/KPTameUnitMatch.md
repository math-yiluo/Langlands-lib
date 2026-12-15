# Tame orbital matching for the compact unit tests

`KPTameUnitMatch` asks for the normalized orbital identity at every matrix
whose $n$th power is regular semisimple. The ordinary function is the
indicator of the integral subgroup. The covering function is supported over
the base of the splitting and takes the value $\varepsilon(a)^{-1}$ on
$a$ times a split lift. Both are compact unit tests when that base is the
integral subgroup. There is no averaging over the scalar matrices.

`kpTameUnitMatch` proves this identity for rank $r+1>1$ and positive degree
$n$ satisfying the first Mezo assumption with twist $c$. The field is
nonarchimedean local of characteristic zero, contains a primitive $n$th
root of unity and has $|n|=1$. The pairing is the Hilbert pairing or its
inverse. The twisted cocycle must have the prescribed torus pairing on the
diagonal, and the splitting must have integral base.
`kpTameUnitMatch_steinberg` verifies the torus hypothesis for the Steinberg
construction from the central kernel, defect identity and skew symmetry.

The integral case uses the Jordan decomposition and factor assembly of
`KPUnitHeckeFactorial`. Tameness gives coprimality with the residue
characteristic. The first Mezo assumption implies coprimality with the
least common multiple of the relevant composites by coprimality with
their product. It also excludes both even degree and any prime divisor of
$n$ bounded by the rank, so the two exceptional factor hypotheses are vacuous.

`kpTameUnitMatch_of_integral` extends this calculation from integral matrices.
Conjugacy transports the identity whenever the matrix has an integral
conjugate. Otherwise the ordinary integrand vanishes everywhere. Any nonzero
covering integrand would give a conjugate of the power lying in the integral
subgroup. By `exists_conj_mem_integralSubgroup_of_pow`, the original matrix
would then have an integral conjugate, so the covering integrand also vanishes.
