# Lie colength on a larger disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11,
pp. 54–55, passes from the geometric disc to a closed point with
finite residue extension. This module treats the change of coefficients
in the Lie colength that measures the dimension of a Picard kernel.

`DiscMapExtension f g` identifies the pullback of a homomorphism
\(f\) on \(K[[t]]\) with a homomorphism \(g\) on \(L[[t]]\) for a
field extension \(L/K\). The identifications are isomorphisms of the
two sources and the two targets making the square commute.
For smooth affine source and target of \(f\) and affine models of \(g\),
`DiscMapExtension.lieColength_eq` gives equality of Lie colengths.

For a flat local extension \(R\to S\), `lieColength_baseChange` first
identifies the new differential with the scalar extension of the old
one using naturality of the smooth Lie module and of the pullback
comparison. Tensoring the cokernel sequence is exact. Consequently the
new cokernel has length equal to the old length times the length of
\(S/\mathfrak m_R S\), by `IsLocalRing.length_baseChange`.
The argument allows infinite length.

In `lieColength_disc` the coefficient extension on series is faithfully
flat and sends \(t\) to \(t\). The extended maximal ideal is therefore
the maximal ideal and the factor is one. Finally `lieColength_iso`
uses the induced linear isomorphism on the target Lie module. The
commuting square and surjectivity of the source differential of the
vertical isomorphism identify the image submodules, giving an
isomorphism of the cokernels.
