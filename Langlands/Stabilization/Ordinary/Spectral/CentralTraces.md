# Trace profiles independent of the compact lift

The application to ordinary characters is in the setting of Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89. Formula (6.6) on p. 89 reads
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
This module gives a derived way to compare ordinary characters after central projection. It does not supply a transfer identity.

Use `CentralHeights.Stages` on the level domain \(D\) with joint height kernel \(K\), centre \(Z\) and \(N=\overline{K Z}\). Fix the level measures and Haar measure \(dn\) on \(N\). For a level unitary class \(\pi\) and a continuous compact test \(f\) finite under left translation by the product of the realized compact factors, `profile` is
\[
 P_f(g)=\int T_f(g r(x))\,d\lambda(x).
\]
Here \(T_f\) is `fibreTrace` with product local kernel Haar measure. The representatives \(r(x)\) and base measure \(d\lambda\) decompose \(dn\) along \(K\) with this same kernel normalization. The shift integral is integrable for each \(g\).

`represent` uses `KernelRank.common_trace` for the admissible action to find a single compactly supported continuous scalar density \(a\) representing the Haar trace and all the fibre traces. `Stages.iterate` gives
\[
 P_f(g)=\int_N a(gn)\,dn.
\]
Consequently `regular` gives continuity and right \(N\)-invariance. `integral` applies the outer measured section with representatives \(s(y)\) and base measure \(d\nu\) to obtain integrability and
\[
 \int P_f(s(y))\,d\nu(y)=\operatorname{tr}\pi(f).
\]

`profile_eq` compares two lifts with identical `CentralLift.project` for the prescribed character. Any continuous right \(N\)-invariant weight \(w\) is a `HeightWeight`. Its multiplication preserves left compact finiteness, commutes with projection and factors out of the profile by `profile_test`. The weighted scalar integral \(\int_D w(g)a(g)\,dg\) therefore equals the operator trace for \(w f\). By `integrated_eq_of_project_eq` these integrals agree for the two lifts. `MeasuredSection.determine` gives equality of the profiles at every representative. The two realizations, choices of sections and local kernel Haar normalizations may differ. Fixing \(dn\) ensures the common normalization of the profiles. This argument gives no equality of the original traces at individual joint heights before averaging.
