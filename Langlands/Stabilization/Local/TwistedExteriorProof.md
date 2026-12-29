# A common support bound and the exterior formula

`Twisted.twistedExterior` proves `TwistedExteriorStatement` from
`ExteriorLaws` and the control data `H : CompactControl S`. Fix an ambient
compact test class $f$. Both support estimates use the singleton
$\{p\}$ for a common regular point and saturation under rational twisted
conjugation. `Conjugators` expresses the right conjugations as a left
action of the opposite group.

* `CompactSystem.SupportStatement` passes `H.weighted` through the
  ordinary recursion. At the top it gives a compact set $U$ for `S.top f`.
* `Weighted.SupportTransferStatement` gives a compact set $V$ for the
  endoscopic row on $f$. In the presentation from `H.lifts p` each point
  of each chosen support matches $p$, so $p$ itself supplies the required
  witness in the singleton. `S.computes` evaluates this presentation as a
  sum. `H.individual` bounds the individual terms and `H.compact` controls
  the images of the saturated sets under matching.

Take $\Omega=U\cup V$. By `saturate_mono`, if $p$ lies outside the
saturation of $\Omega$, then its singleton misses both smaller saturations.
Thus the ordinary and endoscopic compact rows vanish simultaneously.
The same $\Omega$ works for every common regular $p$ at the fixed $f$.

For `Epsilon.Away` take $K=P(\Omega)$, compact by continuity of the Levi
parameter $P$. Any conjugate of $y\in\Omega$ has parameter $P(y)\in K$.
Consequently $P(p)\notin K$ implies the simultaneous vanishing just proved.
Substitution into the assumed `TwistedLinksStatement` leaves

$$
 (I^{\mathcal E}-I)(p,f)
 = I^{\widetilde M}\bigl(p,(\mathrm{ordinaryTheta}-\mathrm{endoscopicTheta})(f)\bigr).
$$

The support argument works for all ambient classes, so it applies in
particular on the test subspace specified by `Epsilon.Away`.
