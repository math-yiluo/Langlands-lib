# Frobenius reciprocity for normalized parabolic induction

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV, §3.4,
uses Frobenius reciprocity to embed an irreducible Harish-Chandra
module in parabolic induction. The formula comes from the same
covariant extension used in §2.7. In the compact picture with left
translation and right covariance, the vector assigned to \(x\) has
restriction \(k\mapsto S(k^{-1}x)\).

`ParabolicFrobeniusStatement` assumes admissibility and the
smooth comparison for the normalized induced representation. The
linear map \(S\) takes values in the zero Levi Harish-Chandra space.
It intertwines the compact and Lie actions of the zero Levi, is zero
on the image of the nilradical action, and intertwines the split action
with the scalar \(\nu+\rho_P\).

In `parabolicFrobenius`, each compact orbit spans a finite-dimensional
space, so weak continuity gives continuity of the compact formula.
Covariance gives a vector of normalized induction, and compact
equivariance gives a finite-dimensional orbit there. Admissibility
makes that vector smooth. Smooth comparison identifies the
representative on \(K\) with the compact formula by continuity, so
evaluation at the identity recovers \(S\).

For Lie equivariance, the real Iwasawa decomposition reduces the
evaluation identity to compact, split, zero Levi, and nilradical
directions. The compact identity follows by differentiating equivariance
along the compact one-parameter subgroup. The other three identities
use the evaluation formulas for the induced action. Equivariance for
compact translations and the adjoint compatibility transport
evaluation at the identity to evaluation at all of \(K\), which
separates induced vectors. Complex linearity gives full Lie
equivariance. The kernel inclusion follows from recovery of \(S\)
at the identity.
