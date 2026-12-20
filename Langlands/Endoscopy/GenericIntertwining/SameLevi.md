# Same-Levi intertwining integrals and their transport by a Weyl lift

## Source

Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §2.3, p. 82: for parabolic subgroups \(P, P'\) with a
common Levi component \(M\), the unnormalized intertwining operator
\(J_{P'|P}(\pi_\lambda)\colon I_P(\pi_\lambda)\to I_{P'}(\pi_\lambda)\) is the
analytic continuation of an integral over (2.3.7)
\(N_{P'}\cap N_P\backslash N_{P'}\), absolutely convergent for
\(\mathrm{Re}\,\lambda\) in an affine chamber; the integrand is
\(f_\lambda(nx)\), as displayed in §A.6 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §A.6
"Proof of Proposition 1.7.2", p. 151, which uses this integral for the pair
\(P_1\) and \(w_1^{-1}P_2=\tilde w_1^{-1}P_2\tilde w_1\), integrating over
\((N_1\cap \tilde w_1^{-1}N_2\tilde w_1)\backslash \tilde w_1^{-1}N_2\tilde w_1\),
and writes the operator of a Weyl element \(w_1\colon M_1\to M_2\) as the left
translation \(L(\tilde w_1)\), \(L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)\),
composed with that same-Levi operator.

## Contents

The file works with the Library's parabolic induction (`Parabolic`,
`Parabolic.ind`, `Parabolic.sections`, `Parabolic.eval`), Weyl lifts (`Lift`,
`Lift.domain`, `Lift.Realizes`, `LiftProduct` from
`Langlands.Endoscopy.GenericIntertwining.WeylProduct`), the Weyl integral
`HasWeylIntegral` and its domain `WeylQuotient N N' w`, the left quotient
\((wNw^{-1}\cap N')\backslash N'\) (from
`Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral`), and `LeviParabolic`
and `Lift.Transports` from `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`.

- `LeviParabolic.Realizes Q Q' π μ J`: for two parabolic decompositions
  `Q, Q' : LeviParabolic M` with the same Levi factor `M`, a representation
  `π` of `M` and a measure `μ` on `WeylQuotient Q.N Q'.N 1`, i.e. on
  \((N_Q\cap N_{Q'})\backslash N_{Q'}\), the intertwining map
  `J : I_Q(π) → I_{Q'}(π)` is given at every section `f` and every point `g` by
  the integral \(\int f(ug)\,du\) over that quotient. It is the Weyl integral
  `HasWeylIntegral` with representative `1`, so the integral is the Library's
  weak integral against the smooth dual of `π`, exactly as in `Lift.Realizes`.
  This is Arthur's unnormalized \(J_{Q'|Q}(\pi)\), required on all sections and
  at every point; it applies to \(\pi_\lambda\) in the range of absolute
  convergence. No normalizing factor is included.
- `Lift.levi_iff`: membership in `D.M` in the form
  \(y\in M_D\iff (\tilde x^{-1})^{-1}y\,\tilde x^{-1}\in M_E\), a restatement
  of the lift's field `carries` used to conjugate parabolic decompositions by
  \(\tilde x^{-1}\).
- `Lift.pullback x : LeviParabolic D.M`: for `x : Lift D E`, the parabolic
  decomposition \(\tilde x^{-1}E\tilde x\) (parabolic subgroup
  \(\tilde x^{-1}P_E\tilde x\), unipotent radical \(\tilde x^{-1}N_E\tilde x\)),
  whose Levi factor is `D.M` because \(\tilde x\) conjugates \(M_D\) onto
  \(M_E\). This is the parabolic \(w_1^{-1}P_2\) of §A.6.
- `Lift.transports_pullback x : x.Transports x.pullback E.toLevi`:
  \(\tilde x\) carries \(\tilde x^{-1}E\tilde x\) onto `E`, so
  `Lift.Transports.left` gives \(L(\tilde x)\colon I_{\tilde x^{-1}E\tilde x}(\pi)\to
  I_E(x\pi)\).
- `LiftProduct.transports_pullback p : a.Transports w.pullback b.pullback`:
  for lifts `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with
  \(\tilde w=\tilde b\,\tilde a\,z\) and `z ∈ D.M` (`p : LiftProduct a b w`),
  \(\tilde a\) carries \(\tilde w^{-1}F\tilde w\) onto
  \(\tilde b^{-1}F\tilde b\). The proof: \(z\) lies in the Levi factor of
  \(\tilde w^{-1}F\tilde w\), hence in its parabolic subgroup, so
  \(c=(\tilde b\tilde a)z(\tilde b\tilde a)^{-1}\) lies in \(P_F\) and
  normalizes \(P_F\) and \(N_F\); conjugation by \(\tilde w\) is conjugation
  by \(\tilde b\tilde a\) followed by conjugation by \(c\). In the notation
  of §A.6 this is \((w_2w_1)^{-1}P_3=w_1^{-1}(w_2^{-1}P_3)\), the relation
  that lets the conjugation of same-Levi operators by \(L(\tilde w_1)\) enter
  the proof of Proposition 1.7.2.
- `Lift.Transports.moved_iff`: \(u\in N_D\) iff
  \(\tilde x u\tilde x^{-1}\in \tilde xN_D\tilde x^{-1}\), the compatibility
  of the subgroups being divided out, in the form used by
  `Plancherel.StandardIntertwining.ambientEquivQuotient`.
- `Lift.Transports.quotient h`: for `h : x.Transports Q E.toLevi` (so
  \(Q=\tilde x^{-1}E\tilde x\)), the homeomorphism
  \[
  (N_D\cap N_Q)\backslash N_Q\;\xrightarrow{\ u\mapsto \tilde xu\tilde x^{-1}\ }\;
  (\tilde xN_D\tilde x^{-1}\cap N_E)\backslash N_E ,
  \]
  from the domain of the same-Levi integral from `D` to `Q` onto the domain
  `x.domain` of the Weyl integral of `x`. `Lift.Transports.quotient_mk`
  records its value on a coset representative, by definition.

## Use

A measure \(\nu\) on \((N_D\cap N_Q)\backslash N_Q\) that
`Lift.Transports.quotient` carries to the measure \(\mu\) of the Weyl integral
of `x` is the measure for which the paper's decomposition
\(J_{P}(w)=L(\tilde w)\circ J_{w^{-1}P'|P}\) holds. That identity is stated
as `WeylDecompositionStatement` in
`Langlands.Endoscopy.GenericIntertwining.WeylDecompositionStatement`.

## Scope

A `Lift D E` requires its representative to conjugate the full Levi `D.M`
onto `E.M` (field `carries`). For the full even orthogonal group the paper's
Weyl set \(W(M_1^\circ,M_2^\circ)\) is defined through the identity components,
and the representation \(w\pi\) of \(M_2\) is defined by
\(w\pi(m')=\pi(\tilde w^{-1}m'\tilde w)\), which presupposes
\(\tilde w^{-1}M_2\tilde w=M_1\); the definitions here apply to the Weyl
elements whose Tits lift has this property.
