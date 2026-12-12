# Galois action on the integers of the inertia fixed field

Let \(K\) be a nonarchimedean local field, \(\Omega\) a chosen separable
closure, \(E\) the fixed field of inertia, and \(W\) its valuation ring.
Normality of inertia makes \(E/K\) Galois. Restriction to \(E\) preserves the
spectral valuation and gives `inertiaFixedFieldIntegerAut` on \(W\). The
theorem `inertiaFixedFieldIntegerAut_apply` compares this restriction to the
original action on \(\Omega\).

`inertiaFixedFieldGeometricResidueMap` includes \(W\) into the valuation ring
of \(\Omega\), reduces, and uses `residueClosureEquiv` to identify the result
with the algebraic closure of the residue field of \(K\). Its composite
with the inclusion of the base integers is ordinary reduction followed by
inclusion into the residue closure. The compatibility with Galois follows
by lifting the residue action to the integers of \(\Omega\) and using the
restriction identity there.
