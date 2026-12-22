# Cancellation of the torus measure scales in the regular elliptic sum of SL₂

This module proves the cancellation half of
[`MeasuresStatement`](Measures.md) and the prescription of masses, and reduces
the whole statement to the existence of transported orbital data:
`SL2.measuresStatement_of` derives `MeasuresStatement` from the hypothesis that
for every number field $F$, presentation $p$, trace index $I$, ambient volume
$dg$ and torus volumes $V$ there is `M : OrbitalData I dg` with
`M.Transported V`.

## Orbital values on a locus

The first section works in any Hausdorff, locally compact topological group
$H$ with a left-invariant measure $dg$ and regular orbital measures `m` on a
set $S$.

* `isClosed_centralizer`: the centralizer $I_x=\{h : h^{-1}xh=x\}$ is closed,
  as the preimage of $\{x\}$ under a continuous map.
* `orbitalValue_twistedConj`, `orbitalValue_of_isConj`: when the centralizer
  measures are conjugate (`CentralizerMeasuresConjugate`), the orbital value
  at $gxg^{-1}$ equals that at $x$. The pushforward of the quotient measure at
  $x$ along conjugation is compatible with the centralizer measure at
  $gxg^{-1}$ (`isCompatible_map_twistedConj`). Compatible quotient measures are
  unique (`IsCompatible.unique`), and the orbital integral is invariant under
  this pushforward (`twistedOrbitalIntegral_map_conj`).
* `orbitalValue_eq_smul`: if the centralizer measure of `n` at $x$ is $c$
  times that of `m`, then the quotient measure of `m` is $c$ times that of
  `n` (`IsCompatible.smul_eq_smul`). Hence the orbital value of `m` is $c$
  times that of `n`.

## Two transported data

Let `M.Transported V` and `N.Transported W` hold.

* `Transports.unique`: a conjugator $g\in\mathrm{GL}_2(R)$ determines
  $gxg^{-1}$, since `toGL` is injective.
* `transported_ext`: two isomorphisms $T_E(\mathbb A)\to I_x$ that are both
  given by $w\mapsto g\,\mathrm{embed}(w)\,g^{-1}$ for the same $g$ are
  equal.
* `OrbitalData.centralizer_eq_smul`: at a point $x$ over $(E,z)$, take a
  transporter $g$. Both data use the same $\phi_g$, so their centralizer
  measures are $(\phi_g)_*dt_E^V$ and $(\phi_g)_*dt_E^W$. Haar uniqueness on
  $T_E(\mathbb A)$ (`isMulLeftInvariant_eq_smul`,
  `haarScalarFactor_pos_of_isHaarMeasure`) gives $dt_E^W = c\,dt_E^V$ with
  $c>0$. So the centralizer measures differ by $c$. The third clause of
  `AdelicVolumeStatement` (proved by `adelicVolume`) gives
  $v_E^W = c\,v_E^V$.
* `OrbitalData.covolume_mul_orbitalValue`: hence
  $v_E^V O^M_x(f) = v_E^W O^N_y(f)$ for conjugate points $x,y$ of the fibre.
  `OrbitalData.traceVolume_mul_orbitalValue` restates this at a trace $t$ with
  `traceVolume`, the covolume at the torus point `I.above t` over $t$.
* `OrbitalData.traceVolume_mul_value` and
  `OrbitalData.traceVolume_mul_diagonal`: the representatives that `M` and
  `N` choose for an adelic class are conjugate. The images in
  $G(\mathbb A)$ of the representatives of a rational class are conjugate
  too, by `MonoidHom.map_isConj` applied to `extendSection`. So the weighted
  values agree.
* `OrbitalData.elliptic_eq`: the regular elliptic sums agree term by term.

## Masses

`isConnectedReductive_group` (from simple connectedness of `SL₂`,
`GroupScheme.SpecialLinear.isSimplyConnected`) and
`isConnectedReductive_torus` (the norm-one torus of a separable quadratic
extension, `GroupScheme.WeilGm.normOne_isTorus_of_finite_separable`) feed the
last clause of `AdelicVolumeStatement`. It gives `exists_volumes`, volume data
with $v_G=1$ and $v_E=2$ for every $E$.

## Sources

The cancellation is the measure argument of Labesse and Langlands,
*L-indistinguishability for SL(2)*,
`labesse-langlands-1979-l-indistinguishability-sl2`, §5, pp. 755–756, (5.7),
and of Kottwitz, *Stable trace formula: elliptic singular terms*,
`kottwitz-1986-elliptic-singular-terms`, §9.6, p. 394, (9.6.1). The Lean
proof follows the route above.
