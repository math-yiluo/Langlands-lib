# Normalized left translations by Weyl lifts

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.7,
Proposition 1.7.2 (p. 25), and §A.6 "Proof of Proposition 1.7.2", p. 151,
which follows Arthur, *The endoscopic classification of representations*,
§2.3.

In §A.6 the normalized operator of a Weyl element \(w_1\colon M_1\to M_2\) is
decomposed as
\[
R_{P_1}(w_1,\pi_\lambda)=\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda),
\qquad
\ell(w_1,\pi_\lambda)=\lambda(w_1)^{-1}\,
\epsilon(1/2,\pi_\lambda,\rho^\vee_{w_1^{-1}P_2|P_1},\psi_F)\,L(\tilde w_1),
\]
where \(w_1^{-1}P_2=\tilde w_1^{-1}P_2\tilde w_1\) is a parabolic subgroup with
Levi factor \(M_1\), \(R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\colon I_{P_1}(\pi_\lambda)\to
I_{w_1^{-1}P_2}(\pi_\lambda)\) is the normalized same-Levi operator, and
\(L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)\) maps \(I_{w_1^{-1}P_2}(\pi_\lambda)\) to
\(I_{P_2}(w_1\pi_\lambda)\). Lemma A.6.1 (p. 151) is the cocycle relation
\[
\ell(w_2w_1,\pi_\lambda)=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda).
\]

## Contents

The file builds the operators of this decomposition on the Library's
parabolic induction (`Parabolic`, `Parabolic.ind`, `Parabolic.sections`,
`Parabolic.eval`) and Weyl lifts (`Lift`, `Lift.act`, `Conjugator`,
`LiftProduct` from `Langlands.Endoscopy.GenericIntertwining.WeylProduct`).

- `LeviParabolic M`: a parabolic decomposition `P = M ⋉ N` with closed `N`,
  whose Levi factor is the given subgroup `M`. `LeviParabolic.toParabolic`
  forgets this to a `Parabolic` whose `M` field is `M` itself, and
  `Parabolic.toLevi D` regards `D` as a `LeviParabolic D.M`; both are
  abbreviations, and `D.toLevi.toParabolic` is `D` by structure eta. Because
  the Levi is fixed in the type, a representation `π` of `D.M` induces to
  every `Q : LeviParabolic D.M` (for instance \(w_1^{-1}P_2\)) with no
  transport of `π`, which is how the paper treats \(I_{w_1^{-1}P_2}(\pi_\lambda)\).
- `Lift.Transports x Q Q'`: the representative `x.rep` of the lift
  `x : Lift D E` conjugates `Q.P` onto `Q'.P` and `Q.N` onto `Q'.N`, that is,
  \(Q=\tilde x^{-1}Q'\tilde x\) as a parabolic decomposition. For `Q' = E.toLevi`
  this is the paper's \(x^{-1}P_2\). `Lift.Transports.conjugator` is the
  resulting `Conjugator Q.toParabolic Q'.toParabolic`.
- `Lift.Transports.left h π κ`: the operator \(\kappa\cdot L(\tilde x)\) from
  `Q.toParabolic.ind π` to `Q'.toParabolic.ind (x.act π)`, the scalar multiple of
  the conjugator's left translation. The lemma `left_eval` records
  \((\kappa L(\tilde x)f)(g)=\kappa\, f(\tilde x^{-1}g)\). With
  \(\kappa=\lambda(x)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{x^{-1}P_2|P_1},\psi_F)\) this is the
  paper's \(\ell(x,\pi_\lambda)\); the file leaves `κ` an arbitrary complex number.
- `Lift.Transports.normalized h π κ R`: for `h : x.Transports Q E.toLevi` and an
  operator `R` from `D.ind π` to `Q.toParabolic.ind π`, the composite
  `(h.left π κ).comp R` from `D.ind π` to `E.ind (x.act π)`. With `R` the
  same-Levi operator \(R_{x^{-1}P_2|P_1}(\pi_\lambda)\) this is the right-hand side
  of the decomposition of \(R_{P_1}(x,\pi_\lambda)\).
- `LiftProduct.cast p π`: for lifts `a : Lift D E`, `b : Lift E F`,
  `w : Lift D F` with `w.rep = b.rep * a.rep * p.z` and `p.z` central in `D.M`,
  the equivalence `(b.act (a.act π)).Equiv (w.act π)` given by the identity of
  the common carrier; it exists because the two actions are equal
  (`LiftProduct.act`). It identifies \(w_2(w_1\pi)\) with \((w_2w_1)\pi\), which
  the paper does without comment. `cast_apply` and `map_cast_eval` record that it
  and its induced map do not change values.
- `LiftProduct.LeftCocycle p h₁ h₂ h π κ₁ κ₂ κ`: for parabolics
  `Q`, `Q'`, `Q''` with Levi factors `D.M`, `E.M`, `F.M` transported by
  `a`, `b` and `w`, the proposition
  `h.left π κ = (map (p.cast π)) ∘ (h₂.left (a.act π) κ₂) ∘ (h₁.left π κ₁)`.
  This is the shape of Lemma A.6.1, with `κ₁, κ₂, κ` the scalars of
  \(\ell(w_1)\), \(\ell(w_2)\), \(\ell(w_2w_1)\). The file defines the relation and
  does not prove it for any scalars.

## Conventions

The paper writes \(\tilde w_2\tilde w_1=\widetilde{w_2w_1}\cdot z(w_2,w_1)\) with
\(z(w_2,w_1)\) central in \(M_1\). `LiftProduct` writes
`w.rep = b.rep * a.rep * p.z`, so `p.z` is the paper's \(z(w_2,w_1)^{-1}\).

For sections on `Q` the value \(f(z^{-1}y)\) at a central element `z` of the Levi
is \(\delta_Q^{1/2}(z^{-1})\pi(z^{-1})f(y)\), with the modulus of `Q` itself.
Unfolding `left_eval`, `LeftCocycle` therefore amounts to
\(\kappa\,\delta_Q^{1/2}(z^{-1})\,\pi(z^{-1})=\kappa_1\kappa_2\) on the carrier, `z = p.z`.
§A.6 proves Lemma A.6.1 in this form: it writes
\(L(\widetilde{w_2w_1})=\omega_{\pi_\lambda}(z(w_2,w_1))\,L(\tilde w_2)\circ L(\tilde w_1)\) and
identifies the central character value with the ratio of the epsilon factors
and \(\lambda\)-constants. The file does not state this reduction.

The target identification uses `LiftProduct.cast`, the identity on values,
and not `LiftProduct.align`, which acts by the normalized inducing action at
\(z^{-1}\) and would absorb the central character the cocycle has to account for.
