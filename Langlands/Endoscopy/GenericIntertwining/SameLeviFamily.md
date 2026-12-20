# Families of same-Levi operators and normalized Weyl operators

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7
(p. 24) and §A.6 "Proof of Proposition 1.7.2" (p. 151); Arthur, *The
endoscopic classification of representations*, §2.3, Proposition 2.3.1
(p. 83).

For a Levi subgroup \(M\) and parabolic subgroups \(Q,Q'\) with Levi factor
\(M\), Arthur normalizes the same-Levi integrals \(J_{Q'|Q}(\pi_\lambda)\) to
operators \(R_{Q'|Q}(\pi_\lambda)\colon I_Q(\pi_\lambda)\to I_{Q'}(\pi_\lambda)\)
and proves the multiplicativity (2.3.9)
\[
R_{Q''|Q}(\pi_\lambda)=R_{Q''|Q'}(\pi_\lambda)\circ R_{Q'|Q}(\pi_\lambda)
\]
for all \(Q,Q',Q''\) with Levi factor \(M\). AGIKMS write the normalized
operator of a Weyl element \(w\colon M_1\to M_2\) as
\[
R_{P_1}(w,\pi_\lambda)=\ell(w,\pi_\lambda)\circ R_{w^{-1}P_2|P_1}(\pi_\lambda),
\]
with \(\ell(w,\pi_\lambda)\) a scalar multiple of the left translation
\(L(\tilde w)f(g)=f(\tilde w^{-1}g)\) from \(I_{w^{-1}P_2}(\pi_\lambda)\) to
\(I_{P_2}(w\pi_\lambda)\). The proof in §A.6 also moves a same-Levi operator
past \(\ell(w_1,\pi_\lambda)\): the operators for \(w_1\pi_\lambda\) on the
conjugated parabolics agree with those for \(\pi_\lambda\) conjugated by
\(L(\tilde w_1)\).

## Contents

The file uses the Library's parabolic induction and Weyl lifts, with
`LeviParabolic`, `Lift.Transports`, `Lift.Transports.left` and
`Lift.Transports.normalized` from
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`, and
`Lift.pullback` and `Lift.transports_pullback` from
`Langlands.Endoscopy.GenericIntertwining.SameLevi`. Throughout, `G` is a
locally compact non-archimedean topological group and `V` a complex vector
space.

- `SameLeviFamily M π`, for a subgroup `M` of `G` and
  `π : Representation ℂ M V`: an abbreviation for the type of functions
  assigning to every ordered pair `Q, Q' : LeviParabolic M` an intertwining
  map `(Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)`, that is,
  a choice of operators \(R_{Q'|Q}(\pi)\colon I_Q(\pi)\to I_{Q'}(\pi)\). No
  property is imposed; any family, for instance Arthur's normalized operators
  at a fixed parameter \(\lambda\), is one.
- `SameLeviFamily.Multiplicative R`: the proposition
  `∀ Q Q' Q'', (R Q' Q'').comp (R Q Q') = R Q Q''`, Arthur's (2.3.9).
- `SameLeviFamily.Conjugates x R R'`, for a Weyl lift `x : Lift D E`, a family
  `R` for `π` on `D.M` and a family `R'` for `x.act π` on `E.M`: the
  proposition that for all `Q, Q' : LeviParabolic D.M`,
  `Q₁, Q₁' : LeviParabolic E.M`, `h : x.Transports Q Q₁` and
  `h' : x.Transports Q' Q₁'`,
  `(h'.left π 1).comp (R Q Q') = (R' Q₁ Q₁').comp (h.left π 1)`, that is,
  \[
  L(\tilde x)\circ R_{Q'|Q}(\pi)=R'_{\tilde xQ'\tilde x^{-1}|\tilde xQ\tilde x^{-1}}(x\pi)\circ L(\tilde x).
  \]
  For the unnormalized integrals this identity is the conclusion of
  `SameLeviConjugationStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviConjugationStatement`); for
  normalized operators it also needs the normalizing scalars on the two sides
  to agree. The file states the relation and proves it for no family.
- `Lift.normalizedOperator x π R κ`, for `x : Lift D E`, a family `R` for `π`
  on `D.M` and `κ : ℂ`: the intertwining map
  `x.transports_pullback.normalized π κ (R D.toLevi x.pullback)` from
  `D.ind π` to `E.ind (x.act π)`, that is,
  \[
  \kappa\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi).
  \]
  Here `x.pullback` is the parabolic decomposition \(\tilde x^{-1}E\tilde x\)
  with Levi factor `D.M`, the paper's \(x^{-1}P_2\). When `R` consists of
  Arthur's normalized operators at \(\lambda\) and `κ` is the scalar of
  \(\ell(x,\pi_\lambda)\), this is \(R_{P_1}(x,\pi_\lambda)\) of §1.7.

## Scope

A `Lift` conjugates the whole Levi factor `D.M` onto `E.M` (field `carries`),
so `Lift.normalizedOperator` covers the Weyl elements of the paper between
Levi subgroups with such representatives. The scalar `κ` is a free complex
number; its identification with the paper's \(\lambda\)-constants and epsilon
factors is not part of this file.
