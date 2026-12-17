# Contraction on selected finite places

For a finite set $S$ of finite places of $\mathbb Q$, `framePlaceProjector`
is the integral finite adele $e_S$ with coordinate $1$ on $S$ and $0$
elsewhere. It is idempotent. `framePlaceModulus` is the positive product
of the rational prime generators of the places in $S$, with empty product
$1$.

`tendsto_framePlaceProjector_pow` gives the scalar convergence used by
`IsFrameOrderLevel.filtration`. If $N$ is a natural number divisible by
the modulus, then $e_S N^n\to 0$ in the finite adeles. At each selected
place $v$, divisibility puts $N$ in the corresponding prime ideal by
`Rat.HeightOneSpectrum.natGenerator_dvd_iff`. Hence the local norm is
strictly less than one by `norm_natCast_adicCompletion_lt_one`, so the
powers tend to zero. At other places the sequence vanishes identically.
All the terms belong to the integral subring. The continuous map
`integralFiniteAdelesProductEquiv` from the product of local integer
rings therefore gives convergence in the restricted product topology.
