# Reduction of the multiplicativity of normalized same-Levi operators to rank one

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3:
the normalized operators
\(R_{P'|P}(\pi_\lambda,\psi_\lambda)=r_{P'|P}(\psi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\)
((2.3.8), p. 82) and Proposition 2.3.1 (p. 83), the multiplicative property
\[
R_{P''|P}(\pi_\lambda,\psi_\lambda)=R_{P''|P'}(\pi_\lambda,\psi_\lambda)\,
R_{P'|P}(\pi_\lambda,\psi_\lambda)\qquad\text{(2.3.9)}
\]
for all \(P,P',P''\in\mathcal P(M)\). Arthur proves the proposition by global
means. The statement here isolates the local part of the argument: once the
unnormalized operators and the normalizing factors are multiplicative along
minimal galleries, (2.3.9) reduces to the case of adjacent parabolics with
\(P''=P\), the comparison of \(J_{P|P'}J_{P'|P}\) with
\(r_{P|P'}r_{P'|P}\).

## Statement

`SameLeviGalleryStatement.{u, v} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, a subgroup `M` of `G`,
`π : Representation ℂ M V`, a set `S : Set (LeviParabolic M)` (standing for
\(\mathcal P(M)\)), a function `d : LeviParabolic M → LeviParabolic M → ℕ`, a
same-Levi family `J : SameLeviFamily M π` and scalars
`r : LeviParabolic M → LeviParabolic M → ℂ`, with `J Q Q'` the operator
\(J_{Q'|Q}\colon I_Q(\pi)\to I_{Q'}(\pi)\) and `r Q Q'` the scalar
\(r_{Q'|Q}\). The definitions are those of the module
`Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`. It assumes

- `ChamberDistance S d`: `d` behaves on `S` like the number of root
  hyperplanes separating two chambers;
- `J.AdditiveOn S d`: \(J_{Q''|Q'}\circ J_{Q'|Q}=J_{Q''|Q}\) for all `Q, Q', Q''`
  in `S` with `d Q Q'' = d Q Q' + d Q' Q''`;
- `ScalarAdditiveOn S d r`: \(r_{Q''|Q}=r_{Q''|Q'}\,r_{Q'|Q}\) for the same
  triples;
- `∀ Q ∈ S, ∀ Q' ∈ S, r Q Q' ≠ 0`;
- `J.AdjacentPlancherelOn S d r`:
  \(J_{Q|Q'}\circ J_{Q'|Q}=r_{Q|Q'}\,r_{Q'|Q}\,J_{Q|Q}\) for `Q, Q'` in `S` with
  `d Q Q' = 1`.

Its conclusion is `(J.normalize r).MultiplicativeOn S`: the family
\(R_{Q'|Q}=r_{Q'|Q}^{-1}J_{Q'|Q}\) satisfies
\[
R_{Q''|Q'}\circ R_{Q'|Q}=R_{Q''|Q}\qquad\text{for all }Q,Q',Q''\in S.
\]
With `S` the parabolics in \(\mathcal P(M)\), `d` their chamber distance, and
`J`, `r` Arthur's unnormalized operators and normalizing factors at a
parameter \(\lambda\) where they are defined, this is (2.3.9) at \(\lambda\).

## Notes

- The hypotheses do not include \(J_{Q|Q}=1\). Multiplicativity of `r` on the
  additive triple \((Q,Q,Q)\) and \(r_{Q|Q}\neq0\) force \(r_{Q|Q}=1\), so the
  adjacent relation reads \(R_{Q|Q'}\circ R_{Q'|Q}=R_{Q|Q}\), and the conclusion
  gives \(R_{Q|Q}\circ R_{Q|Q}=R_{Q|Q}\) but not \(R_{Q|Q}=1\).
- The statement concerns one representation `π`, so it applies at each
  parameter where `J` and `r` are defined and `r` does not vanish. Arthur's
  normalized operators at purely imaginary \(\lambda\) are values of a
  meromorphic family that may be regular where `J` has a pole; extending
  (2.3.9) to such points is not part of this statement.
- The hypotheses are not proved here for any group; each is an input.
