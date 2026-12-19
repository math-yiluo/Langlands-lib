# Stability of factored compact types

Let \(G\) be a topological group with Borel Haar measure \(\mu\). For
compact open subgroups \(K_n\) and characters \(\eta_n\) write
\[
 f_n(k)=\mu(K_n)^{-1}\eta_n(k)^{-1}\quad(k\in K_n)
\]
and extend by zero. The `CompactType` data include these functions as
locally constant, compactly supported tests.

Fix subgroups \(U,P\) and a character \(\chi\) of \(U\). Put
\(V_n=U\cap K_n\) and \(P_n=P\cap K_n\).
`CompactStabilityStatement` assumes the following properties.

* Each \(u\in U\) eventually belongs to \(V_n\), and \(P_n\) is eventually
  contained in each given open subgroup.
* For all sufficiently large \(n\), `CompactType.Factored` gives
  \(K_n=V_n P_n\) with \(\eta_n\) restricting to \(\chi\) and \(1\)
  on these factors. For every \(m\ge n\), `CompactType.Nested` gives
  \(V_n\subseteq V_m\) and \(P_m\subseteq P_n\).
* For all sufficiently large \(n\), every \(u\in V_{n+1}\) intertwining
  \(\eta_n\) belongs to \(K_n\). Here `CompactType.Intertwines` means
  that \(ku=ul\) with \(k,l\in K_n\) implies
  \(\eta_n(k)=\eta_n(l)\).

Then the types satisfy `CompactType.Approximates` for \(U,\chi\)
and `CompactType.Stable`, and for all sufficiently large \(n\)
\[
 f_n*(f_{n+1}*f_n)=
 \frac{\mu(K_n\cap K_{n+1})}{\mu(K_{n+1})}\,f_n.
\]
In particular the scalar uses the same left Haar measure as convolution.

The criterion isolates the subgroup argument for a regular Whittaker
character in the method of Varma, *On a result of Mœglin and Waldspurger
in residual characteristic 2*, Remark 3 and Lemma 9(a), especially
equations (16) and (28). The last hypothesis is essential here for reducing
the support to \(K_n\). Varma's general degenerate setting allows further
double cosets from the stabilizer of the nilpotent element. This statement
does not assert the subgroup hypotheses for any particular choice of
lattices.
