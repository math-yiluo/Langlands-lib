# Betti frames for the Harris coefficient lattices

Write \(\Lambda_U\) for the lattice at level \(U\), \(g\) for the finite
adelic coordinate of a representative, and \(\rho_\ell\) for the action
on the full completed coefficient space. The Betti frame at \(g\) has
lattice \(\rho_\ell(g)\Lambda_U\). The right action of the ordinary level
preserves this lattice. On the rational diagonal, \(\rho_\ell\) is the
scalar extension of `cmHarrisRationalAction`, which is the left action
in the Betti local system.

A scaled arrow \(X\to Y\) has an ordinary transporter element \(a\),
given by `smallCMArrowElement`, and exponent difference \(e\). On adelic
representatives it takes \(g\) to \(ga\). On the lattices it pulls back
by \(\ell^e\rho_\ell(a)\). The frame comparison
`cmHarrisIntegralFrame_transport` rewrites that pullback as multiplication
by \(\ell^e\) from \(\rho_\ell(ga)\Lambda_Y\) to
\(\rho_\ell(g)\Lambda_X\). It follows from
\(\rho_\ell(g)\rho_\ell(a)=\rho_\ell(ga)\) and linearity. The comparison
`cmHarrisTorsionFrame_transport` applies this identity to representatives
of torsion classes and includes the reduction from the source stage to
the target stage.

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), III.2, printed pp. 94–96, construct coefficient
sheaves and transporter pullbacks using reductions of a stable lattice
over the integers of a finite extension of \(\mathbb Q_\ell\).
The formulas here give the fibrewise change of frame for the Library's
simultaneous reductions over a product of coefficient integer rings
and for its scaled transporter maps.
