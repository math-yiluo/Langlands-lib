# The Weyl integral as a left translation of a same-Levi integral

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3.

- §1.7, p. 24: for \(w\in W(M^\circ,M'^\circ)\) with Tits lift \(\tilde w\),
  the unnormalized operator \(J_P(w,\pi_\lambda)\colon I_P(\pi_\lambda)\to
  I_{P'}(w\pi_\lambda)\) is given by the integral
  \[
  (J_P(w,\pi_\lambda)f_\lambda)(g)=\int_{(\tilde wN\tilde w^{-1}\cap N')\backslash N'}
  f_\lambda(\tilde w^{-1}ug)\,du .
  \]
- §A.6, p. 151, following Arthur, *The endoscopic classification of
  representations*, §2.3: with \(w_1^{-1}P_2=\tilde w_1^{-1}P_2\tilde w_1\), the
  normalized operator decomposes as
  \(R_{P_1}(w_1,\pi_\lambda)=\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\),
  where \(R_{w_1^{-1}P_2|P_1}\) is a scalar multiple of the integral over
  \((N_1\cap\tilde w_1^{-1}N_2\tilde w_1)\backslash\tilde w_1^{-1}N_2\tilde w_1\)
  of \(f_\lambda(ug)\), and \(\ell(w_1,\pi_\lambda)\) is a scalar multiple of
  \(L(\tilde w_1)\), \(L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)\).

Removing the scalars, the decomposition rests on the identity of
unnormalized operators
\[
J_{P_1}(w_1,\pi_\lambda)=L(\tilde w_1)\circ J_{w_1^{-1}P_2|P_1}(\pi_\lambda)
\]
in the range of absolute convergence, for the measure on
\((N_1\cap\tilde w_1^{-1}N_2\tilde w_1)\backslash\tilde w_1^{-1}N_2\tilde w_1\)
that conjugation by \(\tilde w_1\) carries to the measure on
\((\tilde w_1N_1\tilde w_1^{-1}\cap N_2)\backslash N_2\). The paper uses this
without stating it separately; it is the change of variables
\(u=\tilde w_1v\tilde w_1^{-1}\):
\[
\int_{(\tilde w_1N_1\tilde w_1^{-1}\cap N_2)\backslash N_2} f(\tilde w_1^{-1}ug)\,du
=\int_{(N_1\cap\tilde w_1^{-1}N_2\tilde w_1)\backslash\tilde w_1^{-1}N_2\tilde w_1}
f(v\,\tilde w_1^{-1}g)\,dv .
\]
The statement below is this identity.

## Statement

`WeylDecompositionStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G` (`LocallyCompactSpace G`, `NonarchimedeanGroup G`),
a complex vector space `V`, parabolic decompositions `D, E : Parabolic G`, a
Weyl lift `x : Lift D E`, a parabolic decomposition `Q : LeviParabolic D.M`
with `h : x.Transports Q E.toLevi` (that is, \(Q=\tilde x^{-1}E\tilde x\)),
and a representation `π : Representation ℂ D.M V`. It assumes

- the Levi `D.M` is closed in `G`, and `π` is smooth (`IsSmooth π`);
- measurable-space structures on `x.domain`, the quotient
  \((\tilde xN_D\tilde x^{-1}\cap N_E)\backslash N_E\), and on
  `WeylQuotient D.N Q.N 1`, the quotient \((N_D\cap N_Q)\backslash N_Q\), and
  measures `μ`, `ν` on them with `MeasurePreserving h.quotient ν μ`, where
  `h.quotient` (`Lift.Transports.quotient`, module
  `Langlands.Endoscopy.GenericIntertwining.SameLevi`) is the homeomorphism
  \(v\mapsto\tilde xv\tilde x^{-1}\) between them;
- intertwining maps `J : I_D(π) → I_E(xπ)` and `J' : I_D(π) → I_Q(π)` with
  `x.Realizes π μ J` (for every section `f` and point `g`, \(J f(g)\) is the
  Weyl integral \(\int f(\tilde x^{-1}ug)\,d\mu(u)\)) and
  `D.toLevi.Realizes Q π ν J'` (for every `f` and `g`, \(J'f(g)\) is the
  same-Levi integral \(\int f(vg)\,d\nu(v)\)).

Its conclusion is `J = (h.left π 1).comp J'`, where `h.left π 1`
(`Lift.Transports.left`, module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`, with scalar `1`) is
the left translation \(L(\tilde x)\colon I_Q(\pi)\to I_E(x\pi)\),
\(L(\tilde x)f(g)=f(\tilde x^{-1}g)\).

Both integrals are the Library's weak integrals against the smooth dual of
`π` (`HasWeylIntegral`), so the hypotheses describe \(\pi_\lambda\) in the
range where the integrals converge for every section and every point; the
normalizing scalars of \(R\) and \(\ell\) and the meromorphic continuation are
not part of this statement.

## Notes

- `IsClosed D.M` and `IsSmooth π` are the standing hypotheses under which the
  Library identifies induced sections with their values; they are not in the
  paper's formula because there they hold for every Levi subgroup and every
  representation considered.
- The equality is of intertwining maps, hence of functions on all of `G` for
  every section. Since `J` and `J'` are determined by the hypotheses, the
  statement also says that the two integral formulas define the same operator
  after left translation.
- The Weyl lift `x` must conjugate the full Levi `D.M` onto `E.M` (field
  `carries` of `Lift`); the statement applies to those Weyl elements.
