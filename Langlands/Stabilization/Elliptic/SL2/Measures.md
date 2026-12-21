# Centralizer measures in the quadratic torus formula

Fix the ambient Haar measure $dg$ on the adelic points of
$G=\mathrm{SL}_2$ over a number field $F$. For every quadratic
extension $E/F$ choose an [adelic volume](../AdelicVolume.md) on
the norm-one torus $T_E$. Denote its full Haar measure by $dt_E$ and
its rational covolume by $v_E$.

`OrbitalData.Transported` specifies the measures in the [orbital
identity](Orbital.md) as follows. For every regular $z\in T_E(F)$
and adelic point $x$ of its geometric class, there is a transporter
$$
g\in\mathrm{GL}_2(\mathbb A),\qquad
x=g\,\mathrm{embed}(z)\,g^{-1}.
$$
For **every** such $g$, the map
$$
\phi_g\colon T_E(\mathbb A)\longrightarrow I_x,\qquad
w\longmapsto g\,\mathrm{embed}(w)\,g^{-1}
$$
is a topological group isomorphism onto the full adelic centralizer.
Here `affineTorusEquiv` gives the norm-one coordinate of $w$.
The required Haar measure on $I_x$ is $(\phi_g)_*dt_E$.
The quotient measure used in $O_x$ is compatible with that measure
and $dg$.

`MeasuresStatement` asserts existence of these orbital data for
every choice of the volume data, as well as existence of volume
data with $v_G=1$ and $v_E=2$ simultaneously. This last assertion
concerns prescribing masses. The arithmetic interpretation of
Tamagawa measures uses the explicit volume hypotheses in
`OrbitalStatement`.

For any continuous, compactly supported $f$ on $G(\mathbb A)$,
changing the torus measures and the choices of representatives
preserves $v_E O_a(f)$ for every adelic class $a$ and preserves the
entire regular elliptic sum. This is the measure cancellation in
Labesse–Langlands (5.7) and Kottwitz (9.6.1). Two transporters for
the same reference point differ on the right by an element of the
commutative quadratic centralizer. Replacing $z$ by its inverse
changes the torus coordinate by inversion, which preserves Haar
measure on this abelian group. These are all the choices by the
[two-point trace fibre](TraceIndex.md). At each trace, scaling
$dt_E$ by $c>0$ scales $v_E$ by $c$ and the compatible quotient
measure by $c^{-1}$.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, pp. 728–729, and §5, pp. 755–756, (5.7) and the two
  representatives before (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§9.1–9.2, pp. 391–392, and §9.6, p. 394, (9.6.1).
