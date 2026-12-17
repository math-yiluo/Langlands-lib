# Field extension invariance of the fibrewise normalization defect

The module `Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect` defines,
for a morphism \(f:Y\to U\) with an action \(\rho\) of a group \(\Gamma\) over
\(U\) and an action \(\kappa\) of \(\Gamma\) on a lattice \(L\), the number
`fibrewiseNormalizationDefect f ρ κ K a` at a point
\(a:\operatorname{Spec}K\to U\). It is the least value of
\[
\dim_K\bigl(\operatorname{Hom}_K(K\otimes_{\mathbb Z}L,K)\otimes_K
H^0(Y_a,\xi_*\mathcal O_Z/\mathcal O_{Y_a})\bigr)^\Gamma
\]
over the normalizations \(\xi:Z\to Y_a\) of the fibre with a lift of the
action, and \(0\) if there is none. When the fibres are cameral curves this is
the expression of Ngô's Corollaire 4.9.4 for \(\delta_a\) (B. C. Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
printed p. 70). Ngô treats \(\delta_a\) as a function on the points of the
base, which presupposes that it does not depend on the choice of geometric
point.

This file states that invariance in general and does not prove it.

## Statement

`FibrewiseDefectExtensionInvariantStatement`: let \(f:Y\to U\) be locally of
finite type and quasi-compact, let \(\Gamma\) be a finite group acting on \(Y\)
over \(U\) by \(\rho\), and let \(\kappa\) be an action of \(\Gamma\) on a
finitely generated free \(\mathbb Z\)-module \(L\). For algebraically closed
fields \(K\), \(K'\), a morphism \(a:\operatorname{Spec}K\to U\) and a morphism
\(e:\operatorname{Spec}K'\to\operatorname{Spec}K\) (that is, a field
embedding \(K\to K'\)),
\[
\texttt{fibrewiseNormalizationDefect}\ f\ \rho\ \kappa\ K'\ (e\circ a)
=\texttt{fibrewiseNormalizationDefect}\ f\ \rho\ \kappa\ K\ a .
\]

## Mathematical background

The fibre \(Y_{e\circ a}\) is the base change of \(Y_a\) along \(K\to K'\). It
is of finite type over \(K'\) and Noetherian. The expected argument runs as
follows. Since \(K\) is perfect, normality is preserved by the extension, so
the base change of a normalization of \(Y_a\) is a normalization of
\(Y_{e\circ a}\). Generic reducedness descends along the faithfully flat
morphism \(Y_{e\circ a}\to Y_a\), so a normalization over \(K'\) exists only if
one exists over \(K\). Normalizations and the lifts of the action are unique,
so each defect set has at most one element. The space of global sections of
the coherent sheaf \(\xi_*\mathcal O_Z/\mathcal O_{Y_a}\) on the Noetherian
scheme \(Y_a\) commutes with the flat base change \(K\to K'\). The invariants
of a finite group are an intersection of finitely many kernels, so they also
commute with this base change, and no condition on the characteristic is
needed.

The hypotheses on \(f\) make the fibres Noetherian. They hold in Ngô's
application, where \(f\) is the split cameral curve, finite over a family of
quasi-compact curves.
