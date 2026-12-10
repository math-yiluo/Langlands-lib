# Finite-dimensional kernels for normalized parabolic induction

Let \(P=MAN\), let \(L_0=(MA)\cap{}^0G\), and give \(K\) its maximal compact
subgroup topology. For basic data \((P,\delta,\nu)\), compactness of \(M\)
implies finite dimensionality of the inducing Hilbert space \(E_\delta\).
In Lean, `ParabolicPair.IsBasicData.finiteDimensional` applies the compact
unitary representation theorem `exists_finiteDimensional_invariant`.
The resulting finite-dimensional invariant subspace is closed and nonzero,
so topological irreducibility makes it all of \(E_\delta\).

For \(f\) continuous with compact support on \({}^{0}G\), write \(I\) for the
inducing representation `ParabolicPair.inducingRep` of \(MAN\). The
kernel `ParabolicPair.inducedCompactPictureKernel` uses the coordinates
\(g=kzn{k'}^{-1}\), with \(z\in L_0\) and \(n\in N\). For
finite-dimensional \(E_\delta\) and measures finite on compact sets, its
value at \((k,k')\) is
\[
 \int_{L_0\times N}
   f\bigl(kzn{k'}^{-1}\bigr) I(zn)
       \,d(\mu_L\otimes\mu_N)(z,n).
\]
The formula omits the scalar relating the chosen product measures to Haar
measure on \({}^{0}G\).

Lean integrates into the Banach space of continuous operator-valued maps
on \(K\times K\). Finite dimensionality upgrades continuity of the
inducing orbit maps to operator norm continuity. All the integrands in
\((z,n)\) are supported in the preimage of
\(K\,\operatorname{supp}(f)\,K\) under \((z,n)\mapsto zn\).
The preimage is compact because multiplication identifies \(L_0\times N\)
with the closed inducing slice.
Continuous evaluation at \((k,k')\) commutes with the integral, giving
`ParabolicPair.inducedCompactPictureKernel_apply`.

The coordinates and covariance producing this kernel follow the induced
trace calculation in Knapp, *Representation Theory of Semisimple Groups:
An Overview Based on Examples* (1986), Chapter X, §3, pp. 347–350. The
finite-dimensional operator-valued realization uses the parabolic
multiplication homeomorphism `ParabolicPair.inducingSliceHomeomorph`.
