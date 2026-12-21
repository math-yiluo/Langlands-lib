# Multiplicativity of same-Levi families on a set of parabolics

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 80–83. For a Levi subgroup \(M\) of \(G\), \(\mathcal P(M)\) is the set of
parabolic subgroups of \(G\) over \(F\) with Levi component \(M\) (p. 80). For
\(P,P'\in\mathcal P(M)\) Arthur defines the normalizing factor
\(r_{P'|P}(\psi_\lambda)\) ((2.3.3), (2.3.6), pp. 80–81), the unnormalized
operator \(J_{P'|P}(\pi_\lambda)\colon I_P(\pi_\lambda)\to I_{P'}(\pi_\lambda)\)
by an integral over \(N_{P'}(F)\cap N_P(F)\backslash N_{P'}(F)\) ((2.3.7),
p. 82), and the normalized operator
\[
R_{P'|P}(\pi_\lambda,\psi_\lambda)=r_{P'|P}(\psi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)
\qquad\text{(2.3.8), p. 82}.
\]
Proposition 2.3.1 (p. 83) asserts the multiplicative property
\[
R_{P''|P}(\pi_\lambda,\psi_\lambda)=R_{P''|P'}(\pi_\lambda,\psi_\lambda)\,
R_{P'|P}(\pi_\lambda,\psi_\lambda)\qquad\text{(2.3.9)}
\]
for any \(P,P',P''\in\mathcal P(M)\).

## Contents

A `LeviParabolic M` (module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`) is any closed
semidirect decomposition \(P=M\ltimes N\) of a subgroup \(P\) of \(G\); this
includes decompositions that are not parabolic subgroups of \(G\), for
instance \(P=M\), \(N=1\), whose induction is all of
\(\operatorname{Ind}_M^G\pi\). The set \(\mathcal P(M)\) is therefore
represented by a set `S : Set (LeviParabolic M)`, and every property below
quantifies over members of `S` only. Throughout, `G` is a locally compact
non-archimedean topological group, `V` a complex vector space,
`π : Representation ℂ M V`, and for a family `R : SameLeviFamily M π` (module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`) the operator
`R Q Q'` is \(R_{Q'|Q}\colon I_Q(\pi)\to I_{Q'}(\pi)\). Scalars follow the same
convention: for `r : LeviParabolic M → LeviParabolic M → ℂ`, `r Q Q'` is
\(r_{Q'|Q}\).

- `ChamberDistance S d`, for `d : LeviParabolic M → LeviParabolic M → ℕ`: a
  structure (a proposition) with fields, for all members of `S`,
  - `self_eq_zero`: `d Q Q = 0`;
  - `symm`: `d Q Q' = d Q' Q`;
  - `eq_of_eq_zero`: `d Q Q' = 0 → Q = Q'`;
  - `exists_adjacent`: if `d Q Q' = k + 1`, there is `Q₁ ∈ S` with
    `d Q Q₁ = 1` and `d Q₁ Q' = k`;
  - `adjacent`: if `d Q₁ Q₂ = 1`, then for every `Q`,
    `d Q Q₂ = d Q Q₁ + 1` or `d Q Q₁ = d Q Q₂ + 1`.
- `ScalarAdditiveOn S d r`: for all `Q, Q', Q''` in `S` with
  `d Q Q'' = d Q Q' + d Q' Q''`, `r Q Q'' = r Q' Q'' * r Q Q'`, that is,
  \(r_{Q''|Q}=r_{Q''|Q'}\,r_{Q'|Q}\).
- `SameLeviFamily.MultiplicativeOn S R`: for all `Q, Q', Q''` in `S`,
  `(R Q' Q'').comp (R Q Q') = R Q Q''`, that is,
  \(R_{Q''|Q'}\circ R_{Q'|Q}=R_{Q''|Q}\). With `S` the parabolics of
  \(\mathcal P(M)\) and `R` Arthur's normalized operators at \(\lambda\), this
  is (2.3.9) at \(\lambda\).
- `SameLeviFamily.AdditiveOn S d R`: the same identity for the `Q, Q', Q''` in
  `S` with `d Q Q'' = d Q Q' + d Q' Q''`.
- `SameLeviFamily.AdjacentInverseOn S d R`: for `Q, Q'` in `S` with
  `d Q Q' = 1`, `(R Q' Q).comp (R Q Q') = R Q Q`, that is,
  \(R_{Q|Q'}\circ R_{Q'|Q}=R_{Q|Q}\).
- `SameLeviFamily.AdjacentPlancherelOn S d r J`: for `Q, Q'` in `S` with
  `d Q Q' = 1`, `(J Q' Q).comp (J Q Q') = (r Q' Q * r Q Q') • J Q Q`, that is,
  \[
  J_{Q|Q'}\circ J_{Q'|Q}=r_{Q|Q'}\,r_{Q'|Q}\,J_{Q|Q}.
  \]
- `SameLeviFamily.normalize J r`: the family `fun Q Q' => (r Q Q')⁻¹ • J Q Q'`,
  that is, \(Q,Q'\mapsto r_{Q'|Q}^{-1}J_{Q'|Q}\), Arthur's (2.3.8) when `J`
  and `r` are his unnormalized operators and normalizing factors at
  \(\lambda\). (Lean's `(0 : ℂ)⁻¹ = 0`, so a vanishing scalar gives the zero
  operator; the statements that use `normalize` assume the scalars nonzero.)

## Origin of the definitions

The parabolics \(Q\in\mathcal P(M)\) correspond to the chambers of the
arrangement of root hyperplanes in \(\mathfrak a_M\) (the kernels of the roots
of \((G,A_M)\)). The distance \(d(Q,Q')\) is the number of these hyperplanes
that separate the chambers of \(Q\) and \(Q'\), equivalently the number of
reduced roots of \(A_M\) that are positive for \(Q\) and negative for \(Q'\).
The fields of `ChamberDistance` are properties of this count: it is zero
exactly on the diagonal and symmetric; two chambers at distance \(k+1\) are
joined by a minimal gallery, whose first step crosses one wall of the first
chamber; and if \(Q_1,Q_2\) are adjacent, separated by a single hyperplane
\(H\), the hyperplanes separating \(Q\) from \(Q_2\) are those separating \(Q\)
from \(Q_1\) with \(H\) added or removed. The triples with
\(d(Q,Q'')=d(Q,Q')+d(Q',Q'')\) are those for which \(Q'\) lies on a minimal
gallery from \(Q\) to \(Q''\).

On such triples the unnormalized operators satisfy
\(J_{Q''|Q}=J_{Q''|Q'}J_{Q'|Q}\) (the integral over
\(N_{Q''}\cap N_Q\backslash N_{Q''}\) factors), and the normalizing factors,
built from the adjoint representations on
\(\hat{\mathfrak n}_{Q'}/\hat{\mathfrak n}_{Q'}\cap\hat{\mathfrak n}_Q\), are
multiplicative as well, since these representations add up along the
triple. For irreducible \(\pi\), adjacent \(Q,Q'\) and \(\lambda\) in general
position, the composite \(J_{Q|Q'}J_{Q'|Q}\) is a scalar, the inverse of a
Plancherel density up to constants, and the relation
`AdjacentPlancherelOn` is its comparison with the normalizing factors. These
facts are the inputs; this file only defines the properties. The module
`Langlands.Endoscopy.GenericIntertwining.SameLeviGalleryStatement` states that
they imply `MultiplicativeOn`.

## Scope

- All properties concern one representation `π`, so they apply at one
  parameter \(\lambda\). The file says nothing about meromorphic continuation.
- `ChamberDistance` is an axiomatic description; the file constructs neither
  the set \(\mathcal P(M)\) nor its distance for any group.
- `SameLeviFamily.Multiplicative` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`) quantifies over all
  of `LeviParabolic M`, including the decomposition \(M\ltimes 1\). If `M` is
  the Levi factor of a proper parabolic subgroup of a reductive p-adic group
  and `π` is nonzero and admissible, no family with \(R_{Q|Q}=1\) for every
  `Q : LeviParabolic M` has that property: applied to \(Q\) and \(M\ltimes 1\)
  it would make the admissible representation \(I_Q(\pi)\) isomorphic to
  \(\operatorname{Ind}_M^G\pi\), which is not admissible. The property (2.3.9)
  of Arthur's operators is `MultiplicativeOn` with `S` the parabolics in
  \(\mathcal P(M)\).
