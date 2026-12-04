# Parabolic support grades through a Jacquet module

Module `Langlands.Representation.Aubert.General.ParabolicSupportGradeJacquet`,
namespace `Langlands.Aubert.General`.

Let \(P=M\ltimes U\) and \(Q=L\ltimes V\) be actual semidirect subgroup
triples of a nonarchimedean, locally compact Hausdorff group \(A\), and let
\(w\) represent the orbit through \(Pw^{-1}\). The target intersection
\(R=L\cap wPw^{-1}\) has a decomposition \(R=M'\ltimes U'\), and
\(X=V\cap wPw^{-1}\). This module extends the surviving-grade comparison of
`Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor` to
orbits on which the inducing representation acts nontrivially on
\(w^{-1}Xw\).

## Hypotheses

Besides the hypotheses of the surviving comparison (closed subgroups,
continuous Levi projections, compact containment of the radicals,
\(\operatorname{pr}_L\) preserving \(Q\cap wPw^{-1}\), and
\(w^{-1}U'w\subseteq U\)), the comparison uses subgroups
\(M'',N'\le M\) of the source Levi with

- \(N'\) closed in \(M\), a limit of compact subgroups, and normalized by
  \(M''\);
- \(wN'w^{-1}\subseteq V\) (`hNV`);
- the Levi component \(\operatorname{pr}_M(p)\) of every \(p\in P\) with
  \(wpw^{-1}\in V\) lies in \(N'\) (`hNP`);
- a topological group isomorphism \(c:M'\simeq M''\) given by inverse
  conjugation by \(w\) (`hc`);
- the modulus identity, for \(l\in R\),
  \[
    \delta_V(l)\,\delta_U(c(\operatorname{pr}_{M'}l))\,
    \delta_{N'}(c(\operatorname{pr}_{M'}l))
    =\delta_X(l)^2\,\delta_{U'}(l),
  \]
  where \(\delta_W\) is the Haar scaling character for conjugation on
  \(W\) (`closedRestrictCharacter`, `closedNormalizerCharacter`).

## Results

- `coinvariantsKer_eq_relations`: if a representation \(\rho\) of \(K\)
  acts through a surjection \(f:K\to N\) followed by a representation
  \(\sigma\) on the same space, the coinvariant relations of \(\rho\) are
  the Jacquet relations of \(\sigma\) along \(N\).
- `twistCoinvariantsEquivOfKerEq`: twisted coinvariants along a normal
  subgroup are identified with a representation on the quotient by the same
  submodule, when the actions agree up to the given scalars.
- `jacquet_scalar_identity`: if
  \(m_Vm_Um_N=m_X^2m_{U'}\) for positive reals, then
  \(m_V^{-1/2}(m_V/m_X)m_U^{1/2}=m_{U'}^{1/2}m_N^{-1/2}\).
- `jacquet_coefficientProjection`: on \(R\), the coefficient projection
  \(x\mapsto\operatorname{pr}_M(w^{-1}xw)\) is
  \(c\circ\operatorname{pr}_{M'}\).
- `jacquet_coefficientProjection_ker`: on the kernel of
  \(\operatorname{pr}_L\) inside \(Q\cap wPw^{-1}\), that is on \(X\), the
  coefficient projection is a surjection onto \(N'\).
- `closedHalfCharacter_eq_one_of_le_levi`: \(\delta_U^{1/2}\) is trivial on
  a subgroup of \(M\) that is a limit of compact subgroups.
- `nonempty_orbitPiece_compactInduced_jacquet_iso`: the normalized
  \(V\)-coinvariants of the Mackey orbit piece of \(\delta_U^{1/2}\sigma\)
  are the compact induction from \(R\) of
  \(\delta_{U'}^{1/2}\,(r_{N'}\sigma\circ c\circ\operatorname{pr}_{M'})\),
  where \(r_{N'}\sigma\) is `normalizedJacquetFunctor N' M'' hN' hM''N'`
  applied to \(\sigma\), the normalized Jacquet module of \(\sigma\) along
  \(N'\) as a representation of \(M''\).
- `nonempty_orbitPiece_normalizedInduction_jacquet_iso`: if
  \(R\backslash L\) is compact, the same object is the normalized smooth
  induction \(i_R^L\) of the pullback of \(r_{N'}\sigma\) along \(c\).
- `nonempty_jacquetSupportFiltration_graded_jacquet_iso`: if moreover
  \(A\) is σ-compact and \(P\backslash A\) is compact, the grade of the
  support filtration of \(r_Q\circ i_P\) at an orbit of an ordered
  double-coset cover is isomorphic to that normalized induction.

## Proof

The compact form follows the surviving comparison. Let
\(S=\operatorname{pr}_L^{-1}(R)\subseteq Q\) be the stage subgroup
(`survivorStage`) and \(H=Q\cap wPw^{-1}\subseteq S\). The orbit piece
carries the inducing coefficient \(\rho_H\) of \(H\),
\(h\mapsto\delta_U^{1/2}\sigma\) at the coefficient projection
\(p(h)=\operatorname{pr}_M(w^{-1}hw)\) (`survivorInducingCoefficient`).
After `orbitPieceCoinvariantsIso`,
`Induction.Coefficient.splitStagesCoveredCompactEquiv` uses the restriction
\(S\to R\) of the Levi projection \(\operatorname{pr}_L\)
(`Induction.splitStagesRetraction`), whose section is the Levi inclusion
\(R\to S\) (`survivorStage_comap` identifies the preimage of \(S\) in
\(L\) with \(R\)). It expresses the coinvariants as compact induction
from \(R\) of the coinvariants of \(\rho_H\) along
\(\ker\operatorname{pr}_L\cap H\), on which \(l\in R\) acts by \(\rho_H\)
evaluated at the section \(a:R\to H\), \(a(l)=l\)
(`Induction.splitStagesInducingSection`), twisted by \(\delta_V^{-1/2}\)
and the split-stage Haar ratio \(\delta_V/\delta_X\)
(`Induction.splitStagesAmbientHaarRatio_apply`).
On \(\ker\operatorname{pr}_L\cap H\) the coefficient projection takes values
in \(N'\) and is onto \(N'\), and \(\delta_U^{1/2}\) is trivial on \(N'\).
Hence the coinvariant relations of \(\rho_H\) on this kernel are exactly
the Jacquet relations of \(\sigma\) along \(N'\)
(`coinvariantsKer_eq_relations`), and the coefficient coinvariants are the
carrier of \(r_{N'}\sigma\). At \(l\in R\) the source Levi component of
the section value is \(p(a(l))=c(\operatorname{pr}_{M'}l)\)
(`jacquet_coefficientProjection`), so \(l\) acts on the coefficient
coinvariants by \(\delta_U^{1/2}\sigma\) at \(c(\operatorname{pr}_{M'}l)\),
while the target acts by
\(\delta_{U'}^{1/2}(l)\,\delta_{N'}^{-1/2}(c(\operatorname{pr}_{M'}l))\)
times the same action on Jacquet classes; the modulus identity and
`jacquet_scalar_identity` match the scalars. The normalized form uses
`Induction.compactSmoothIso`, and the graded form uses
`jacquetSupportOrbitIso`.

These steps implement the orbit term \(\Phi_Z\) of Bernstein–Zelevinsky,
Theorem 5.2 with §§5.1–5.4, printed pp. 459–461 (PDF pp. 20–22)
(literature ID `bernstein-zelevinsky-1977-induced-i`, SHA-256
`8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`), for the
trivial characters \(\theta,\psi\), in which \(N'\) plays the role of
\(V'=M\cap w^{-1}(V)\) and the Jacquet module along it appears as the
functor \(r_{V',\psi'}\). When \(N'\) is trivial the result reduces to the
surviving comparison.
