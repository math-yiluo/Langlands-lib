# Jacquet families for the split chart

`HasJacquet` asks for an entire Jacquet family on the canonical cell, with the prescribed character, measure and inducing form, that is nonzero at every parameter.

This module derives the two families needed for the split calculation of AGIKMS v3, §2.6, pp. 52–53, from `CuspidalJacquetExistence`. It uses the normalization of the Jacquet integral and the intertwining operator of §1.7, pp. 24–25, in the right covariant smooth model of `ArchimedeanModels`. The continuation theorem is a hypothesis.

For a full split chart `p` let the lift `w` have the specified Weyl representative. If an element of the upper radical is the Weyl conjugate of an element of the zero Levi, it also belongs to the Levi by `w.conjM`. Computing its Levi projection using the two decompositions forces the element and its conjugate to be trivial. Thus any continuous Hilbert space functional $\ell$ nonzero on some smooth vector satisfies `SmoothWhittaker` for this cell. The seminorm $v\mapsto |\ell(v)|$ with the empty word gives continuity in the smooth topology.

For a minimal cuspidal pair, `exists_family` uses `genericCell` and this smooth functional to apply cuspidal continuation to a unitary irreducible discrete series on the zero Levi. `real_families` and `complex_families` apply it twice, to $\sigma$ and $w\sigma$, requiring the discrete series condition and a smooth nonvanishing witness for the same $\ell$ on each representation. Unitarity of the translate follows by pullback along `w.levi`.

Assume also a unitary character datum $d$ whose norm-one diagonal action on $\ell$ is given by `SplitCompact`. Use the scaled additive character with parameter $a$ and the positive measure scale $c$ with $c^2=|a|$ over $\mathbb R$ or $c=\|a\|$ over $\mathbb C$. The two entire Jacquet families are nonzero at every parameter. By `real_coefficient` and `complex_coefficient` the same families work throughout $0<\Re\nu(H)<1$, giving
$$
  \gamma_d\bigl(\nu(H)/[F:\mathbb R]-d.\mathrm{exponent}\bigr)
    \,\Omega'_{w\nu}(J f)=\Omega_\nu(f).
$$
Here $J$ is `standardOperator` for the chart measure, and the gamma factor belongs to the single character grade. The argument concerns this split case and does not identify a general ambient adjoint representation with that grade.
