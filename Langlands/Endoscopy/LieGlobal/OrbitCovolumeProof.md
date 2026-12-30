# Descent of an integrable summand

`orbitCovolume` treats the identically zero summand directly. Otherwise
write \(U,V\) for the continuous descents of \(F\) to \(L\backslash G\)
and \(C\backslash G\). The equivalence between \(L\) and its copy inside
\(C\) carries counting measure to counting measure.

Apply `IsCompatible.lintegral_in_stages` to the extended norm of \(U\).
On the fiber above \(Cg\) its value is constantly \(\lVert F(g)\rVert\)
by left invariance. Thus

\[
\int |U|\,d\nu_L = \left(\int |V|\,d\nu_C\right)\nu_D(L\backslash C)
\]

in the extended nonnegative reals. The first factor on the right is
nonzero. Indeed, a zero integral would give \(V=0\) almost everywhere,
hence everywhere by continuity and positivity of the compatible measure
on nonempty open sets. The left side is finite by integrability, so the
second factor is finite. `IsCompatible.integral_descend_stages` now gives
both the integrability of \(V\) and the complex integral formula.
