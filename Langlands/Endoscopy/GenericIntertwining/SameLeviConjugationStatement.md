# Conjugation of same-Levi integrals by a Weyl lift

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §A.6
"Proof of Proposition 1.7.2", p. 151. The second equality of the displayed
computation there moves the same-Levi operator past \(\ell(w_1,\pi_\lambda)\):
\[
R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)
=\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda),
\]
where \(\ell(w_1,\pi_\lambda)\) is a scalar multiple of
\(L(\tilde w_1)\), \(L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)\), and the same-Levi
operators \(R_{Q'|Q}\) are scalar multiples of the integrals
\[
(J_{Q'|Q}(\pi_\lambda)f)(g)=\int_{(N_Q\cap N_{Q'})\backslash N_{Q'}}f(ug)\,du
\]
of Arthur, *The endoscopic classification of representations*, §2.3, p. 82.
The paper uses the equality without separate comment. Before normalization it
is the identity
\[
L(\tilde x)\circ J_{R|Q}(\pi)=J_{\tilde xR\tilde x^{-1}|\tilde xQ\tilde x^{-1}}(x\pi)\circ L(\tilde x),
\]
which follows from the change of variables \(u=\tilde xv\tilde x^{-1}\):
\[
\int_{(N_{Q'}\cap N_{R'})\backslash N_{R'}} f(\tilde x^{-1}ug)\,d\nu'(u)
=\int_{(N_Q\cap N_R)\backslash N_R} f(v\,\tilde x^{-1}g)\,d\nu(v),
\qquad Q'=\tilde xQ\tilde x^{-1},\ R'=\tilde xR\tilde x^{-1},
\]
when conjugation carries \(\nu\) to \(\nu'\). The statement below is this
identity. The normalized equality in the paper also needs the normalizing
scalars of the two same-Levi operators to agree; those scalars are not part
of this statement.

## Statement

`SameLeviConjugationStatement.{u, v} : Prop` quantifies over a locally
compact non-archimedean group `G`, a complex vector space `V`, parabolic
decompositions `D, E : Parabolic G`, a Weyl lift `x : Lift D E`, parabolic
decompositions `Q, R : LeviParabolic D.M` and `Q', R' : LeviParabolic E.M`
with `h : x.Transports Q Q'` and `h' : x.Transports R R'` (so
\(Q'=\tilde xQ\tilde x^{-1}\), \(R'=\tilde xR\tilde x^{-1}\) as parabolic
decompositions), and a representation `π : Representation ℂ D.M V`. It
assumes

- `D.M` is closed in `G` and `π` is smooth;
- measures `ν` on `WeylQuotient Q.N R.N 1`, the quotient
  \((N_Q\cap N_R)\backslash N_R\), and `ν'` on `WeylQuotient Q'.N R'.N 1`, the
  quotient \((N_{Q'}\cap N_{R'})\backslash N_{R'}\), and a map `φ` between
  these quotients with \(\varphi([v])=[\tilde xv\tilde x^{-1}]\) for every
  \(v\in N_R\) and `MeasurePreserving φ ν ν'`. The first condition determines
  `φ`, because the quotient map is surjective;
- intertwining maps `J : I_Q(π) → I_R(π)` and `J' : I_{Q'}(xπ) → I_{R'}(xπ)`
  with `Q.Realizes R π ν J` and `Q'.Realizes R' (x.act π) ν' J'`
  (`LeviParabolic.Realizes`, module
  `Langlands.Endoscopy.GenericIntertwining.SameLevi`): for every section `f`
  and every point `g`, \(Jf(g)=\int f(vg)\,d\nu(v)\) and
  \(J'f(g)=\int f(ug)\,d\nu'(u)\), as weak integrals against the smooth duals
  of `π` and `xπ` respectively.

Its conclusion is `(h'.left π 1).comp J = J'.comp (h.left π 1)`, an equality
of intertwining maps \(I_Q(\pi)\to I_{R'}(x\pi)\), where `h.left π 1` and
`h'.left π 1` (`Lift.Transports.left` with scalar `1`, module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`) are the left
translations \(L(\tilde x)\colon I_Q(\pi)\to I_{Q'}(x\pi)\) and
\(L(\tilde x)\colon I_R(\pi)\to I_{R'}(x\pi)\).

## Notes

- `xπ = x.act π` is `π ∘ (m' ↦ x̃⁻¹ m' x̃)` on the same space `V`. Its smooth
  dual is that of `π`, so the two weak integrals are comparable.
- In the reduction `MultiplicativeReductionStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.MultiplicativeReductionStatement`)
  the conjugation hypothesis `(h₁'.left π 1).comp B = A₂.comp (h₁.left π 1)` is
  this conclusion with `R = Q₃`, `Q = Q₂`, `R' = Q₃'`, `Q' = E.toLevi` and
  `x = a`, once `B` and `A₂` are the same-Levi integrals multiplied by equal
  normalizing scalars.
- The Weyl lift must conjugate the full Levi `D.M` onto `E.M` (field `carries`
  of `Lift`); the statement applies to those Weyl elements.
