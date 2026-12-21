# Rational nilpotent orbits for even special orthogonal groups

Let \(F\) be a nonarchimedean local field of characteristic zero,
\(m\ge 0\) and \(d\in F^\times\). Use the even orthogonal space of
dimension \(2m+2\) in `EvenOrthogonal`, with Gram matrix `gram m d`.
The rational group `Generic.evenPoints m d` consists of determinant-one
isometries. It acts on `lieSpace m d` by `Generic.evenAdjoint m d`.

`EvenNilFiniteStatement` asserts finiteness of the set of orbits
of nilpotent matrices in this Lie algebra, for every \(d\). It includes
the zero matrix. This is the even special orthogonal instance of the
orbit finiteness needed for the local character expansion in AGIKMS,
Appendix D.4, pp. 188–189. Keeping the determinant condition matters
when distinguishing connected orbits as in Remark D.2.2.
