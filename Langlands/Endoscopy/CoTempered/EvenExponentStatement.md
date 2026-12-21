# Exponents on full even orthogonal groups

`ClassicalTits.Even.FullSystem.ExponentStatement` formulates the two
Jacquet exponent consequences used in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, Lemma 7.2.3 p. 125, derived from
the parabolic convention in §1.2 p. 17, Theorem C.1.3 and Lemma C.2.3
in Appendix C.1–C.2 pp. 165–168 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Let $F$ be a finite extension of $\mathbb Q_p$, $m\ge0$ and $d\in F^\times$.
The full group $G$ is `fullPoints m d` for $H^m\perp\langle2,-2d\rangle$,
and $G^\circ$ is its determinant-one subgroup `special m d`.
Use local-field data $T$ with the canonical topology of $F$. The statement
asks for `Consequences` separately for the standard full parabolics and
for their full family of conjugates. Both use their specified product
coordinates. For $m>0$ the standard cuts have sizes $1$ through $m$,
with two additional choices of size $m+1$ in the split case. At $m=0$
there are no proper standard cuts. See `EvenConjugates` for the binary
case and the separate trivial residual group in dimension zero.

Assume a connected rational realization $D$ of $G^\circ$. For the system
under consideration assume charts on the intersections with $G^\circ$.
For each maximal proper full parabolic, `CutData` specifies the point
images of the parabolic, Levi and unipotent radical, a split-component
cocharacter acting by the GL scalar and contracting the indicated radical,
and identification with a conjugated standard triple. Its standard type
is arbitrary. This permits the last common split cut whose intersection
lies strictly inside each terminal parabolic.

Here occurrence at $s$ means that some normalized Jacquet module at a
maximal proper cut has an irreducible tensor subquotient with GL factor
$\rho_0|\det|^s$ for $\rho_0$ irreducible, unitarizable and supercuspidal.

* For irreducible $\pi$, assume `D.TemperedRestriction π`, the connected
  normalized tempered exponent criterion for **every** simple subquotient
  of $\pi|_{G^\circ}$. This is the restriction input for a tempered full
  representation. Then `CasselmanNonnegative` says every such $s$ is
  nonnegative.
* For irreducible admissible $\pi,\pi'$, assume `D.AubertRestriction π π'`.
  Each simple subquotient of the source restriction has a connected Aubert
  dual among those of the target restriction. This is the required
  compatibility for a full Aubert pair. Assume also `Opposition` for the
  charts. Each cut admits a partner whose connected type is opposite,
  with the target standard blocks and inverse-transpose GL action up to
  inner conjugation. Then `AubertExponentReflection` asserts that occurrence
  at $s$ for $\pi$ implies occurrence at $-s$ for $\pi'$.

These are conditional implications. The charts, the restriction results
for tempered representations and Aubert pairs, and opposition are separate
inputs. The full representation may restrict reducibly.
