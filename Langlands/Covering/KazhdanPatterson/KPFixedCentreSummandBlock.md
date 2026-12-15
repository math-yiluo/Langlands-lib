# The product integral on a discrete summand

`HasKPBlockTrace F a` means that the vector map $F$ is realized by a trace-class continuous linear operator with trace $a$. It is preserved by scaling the map and trace by the same complex scalar, using the trace ideal property and trace linearity.

`kpSummandBlockTrace` evaluates the product integral of the genuine restricted tensor against the action on an irreducible discrete automorphic summand $X$. It uses the spherical hypotheses of `kpSummandProductTraceData` off the selected finite places, the prescribed irreducible admissible local models at the selected places, and an irreducible invariant archimedean subspace $W$ with the common level condition there. The tensor is one on lifted tail levels, pulls back to Schwartz–Bruhat factors $f_p$ at the selected places, and has integrable product $b$ at infinity. Assume the integral against $b$ on $W$ is given by a trace-class operator $Y$.

With the product of the selected Haar measures, the measure at infinity and probability Haar measure on the compact tail, the integral is trace class on $X$. Its trace is

$$
\left(\prod_p \operatorname{tr}\rho_p(f_p)\right) \operatorname{tr}Y.
$$

Continuity of the right action gives continuous orbits in block coordinates. `exists_kpSecondBlock_operator` gives a commuting operator on $X$ restricting to $Y$. Apply `kpTestBlock_action` to write the integral as the local product composed with this operator and the outside projection. Separation by occurrences, commutation of different local actions, and the final trace identity are supplied by `kpSummandProductTraceData`.
