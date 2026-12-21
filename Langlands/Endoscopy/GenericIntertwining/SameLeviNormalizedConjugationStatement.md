# Conjugation of normalized same-Levi families extended by zero

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3: the
normalized operators
\(R_{P'|P}(\pi_\lambda,\psi_\lambda)=r_{P'|P}(\psi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\)
((2.3.8), p. 82), defined for \(P,P'\in\mathcal P(M)\), and Proposition 2.3.1
(p. 83).

H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §A.6, proof of the multiplicativity of the normalized
intertwining operators \(R_P(w,\pi_\lambda)\) (p. 151). Writing
\(R_{P_1}(w_1,\pi_\lambda)=\ell(w_1,\pi_\lambda)\circ R_{w_1^{-1}P_2|P_1}(\pi_\lambda)\)
with \(\ell(w_1,\pi_\lambda)\) a nonzero multiple of the left translation
\(L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)\), the second equality of that proof
moves \(\ell(w_1,\pi_\lambda)\) across a normalized same-Levi operator:
\[
R_{w_2^{-1}P_3|P_2}(w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)
=\ell(w_1,\pi_\lambda)\circ
R_{w_1^{-1}w_2^{-1}P_3|w_1^{-1}P_2}(\pi_\lambda).
\]
This is the identity
\[
L(\tilde x)\circ R_{Q'|Q}(\pi_\lambda,\psi_\lambda)
=R_{\tilde xQ'\tilde x^{-1}|\tilde xQ\tilde x^{-1}}(x\pi_\lambda,\psi_\lambda)\circ L(\tilde x)
\]
for a Weyl lift \(\tilde x\). The statement here isolates its formal part: the
conjugation identity for the normalized operators follows from the identity
for the unnormalized operators \(J_{Q'|Q}\) together with the equality of the
normalizing factors on conjugate pairs.

## Statement

`SameLeviNormalizedConjugationStatement.{u, v} : Prop` quantifies over a locally
compact non-archimedean group `G`, a complex vector space `V`, parabolic
decompositions `D, E` of `G`, a Weyl lift `x : Lift D E`,
`π : Representation ℂ D.M V`, sets `S : Set (LeviParabolic D.M)` and
`S' : Set (LeviParabolic E.M)` (standing for \(\mathcal P(M)\) and
\(\mathcal P(xM)\)), same-Levi families `J : SameLeviFamily D.M π` and
`J' : SameLeviFamily E.M (x.act π)`, and scalars
`r : LeviParabolic D.M → LeviParabolic D.M → ℂ` and
`r' : LeviParabolic E.M → LeviParabolic E.M → ℂ`, with `J Q Q'` the operator
\(J_{Q'|Q}\colon I_Q(\pi)\to I_{Q'}(\pi)\) and `r Q Q'` the scalar
\(r_{Q'|Q}\). Here `x.Transports Q Q₁` says that the representative
\(\tilde x\) of `x` conjugates `Q` onto `Q₁`, and for such a proof `h`,
`h.left π 1 : I_Q(π) → I_{Q₁}(xπ)` is the left translation \(L(\tilde x)\)
(module `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`). It assumes

- `x` carries `S` onto `S'`: whenever `x.Transports Q Q₁`, `Q ∈ S ↔ Q₁ ∈ S'`;
- for all `Q, Q'` in `S` and all `Q₁, Q₁'` with `h : x.Transports Q Q₁` and
  `h' : x.Transports Q' Q₁'`,
  `(h'.left π 1).comp (J Q Q') = (J' Q₁ Q₁').comp (h.left π 1)`, that is,
  \(L(\tilde x)\circ J_{Q'|Q}(\pi)=J'_{Q_1'|Q_1}(x\pi)\circ L(\tilde x)\);
- for the same pairs, `r Q Q' = r' Q₁ Q₁'`, that is,
  \(r_{Q'|Q}=r'_{Q_1'|Q_1}\).

Its conclusion is

```
SameLeviFamily.Conjugates x (SameLeviFamily.extendByZero S (J.normalize r))
  (SameLeviFamily.extendByZero S' (J'.normalize r'))
```

Here `J.normalize r` is the family \(r_{Q'|Q}^{-1}J_{Q'|Q}\) (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`),
`SameLeviFamily.extendByZero S R` agrees with `R` on `S × S` and is `0`
elsewhere (module `Langlands.Endoscopy.GenericIntertwining.LeviChambers`), and
`SameLeviFamily.Conjugates x R R'` (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`) asks
\(L(\tilde x)\circ R_{Q'|Q}=R'_{Q_1'|Q_1}\circ L(\tilde x)\) for all `Q, Q'`
and all `Q₁, Q₁'` with `x.Transports Q Q₁` and `x.Transports Q' Q₁'`.

With `S` and `S'` the parabolics in \(\mathcal P(M)\) and \(\mathcal P(xM)\),
`J`, `J'` Arthur's unnormalized operators for \(\pi_\lambda\) and
\(x\pi_\lambda\) and `r`, `r'` the normalizing factors for \(\psi_\lambda\) and
\(x\psi_\lambda\), the conclusion is the conjugation identity above for
Arthur's normalized operators at \(\lambda\).

## Notes

- `SameLeviFamily.Conjugates` quantifies over all closed decompositions with
  Levi factor `D.M`, while Arthur's operators are only defined on
  \(\mathcal P(M)\times\mathcal P(M)\). Extending by zero makes the families
  total; the first hypothesis guarantees that a pair in `S × S` is carried to a
  pair in `S' × S'` and a pair outside to a pair outside, where both sides of the
  identity vanish.
- The hypotheses are not proved here for any group; each is an input. For the
  unnormalized integrals the conjugation identity is the conclusion of
  `SameLeviConjugationStatement`; the equality of the normalizing factors on
  conjugate pairs is a separate input.
