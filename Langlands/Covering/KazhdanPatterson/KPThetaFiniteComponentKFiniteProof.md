# Finite-place isotypy for compact-finite sections

`kpThetaFiniteComponentKFinite` proves `KPThetaFiniteComponentKFiniteStatement`
for the residue span obtained from archimedean compact-finite sections. Fix
the continuation and residue map in the statement and a finite place \(v\).
Write \(I\) for the local long intertwiner.

The proof applies `kpThetaFiniteComponentKFiniteReduction` to two results.
By `kpExceptionalResidueLocalFactorizationKFiniteStatement_holds`, the
sections are spanned by the images of equivariant maps \(T\) from the
local principal series for which \(\theta(Tx)=0\) whenever \(Ix=0\).
The reduction uses linearity and equivariance of the residue on these
sections to obtain equivariant maps
\[
  V_0(\omega_v)=\operatorname{im} I \longrightarrow V_\theta,
  \qquad Ix\longmapsto\theta(Tx).
\]
Their images span the compact-finite residue space \(V_\theta\).
By `kpExceptionalResidueNonvanishingKFinite`, some section has nonzero
residue, so at least one of these maps is nonzero.
