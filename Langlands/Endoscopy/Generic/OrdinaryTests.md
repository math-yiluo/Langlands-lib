# Ordinary matching in Lie algebra coordinates

`OrdinaryTestsStatement` gives the Lie algebra tests used in the proper
endoscopic step of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.3, pp. 182–187. It allows a
general target, with no product decomposition.

Work over a characteristic zero nonarchimedean local field with algebraic
closure $K$. Fix an ordinary context carrying roots, ordinary geometry
for the Lie datum $D$, and three compatible kernels $P,R,Q$. Assume the
ordinary comparison for $D$, the identity comparison on the target, Howe
finiteness and the orbital integral bound, in the forms
`OrbitalHoweStatement` and `OrbitalBoundStatement`.

Use continuous linear isometries of the invariant bilinear forms to
present the source and target Lie algebras in the coordinates of the
tests. Take symmetric nondegenerate forms in these coordinates and use
the pushforwards of the self-dual measures. The rows $X,Y$ may use
different acting groups provided that their distributions evaluate each
test as the corresponding weighted orbital sum on its pullback.

The Fourier transfer scalar for the two forms equals $\gamma_P/\gamma_Q$.
Equality of the rows detects ordinary matching. Source coset volumes are
interpolated by target coset volumes. For any two finite lists of cosets,
the same linear combination of volume rows gives the target character
integrals and the source character integrals scaled by this Fourier scalar.

If the regular orbit dimensions are constant on each side and the Lie
datum is homogeneous under square dilation, the two normalized orbital
rays at $s^n$ are evaluations at a single other row. Its target point is
$(s^n)^2$ times the original target point. This uses the respective
regular dimensions, which can differ.
