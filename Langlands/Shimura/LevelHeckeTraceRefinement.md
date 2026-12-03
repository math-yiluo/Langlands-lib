# Double-coset operators through a refinement

For compact open levels \(K,L\) and a translating element \(g\), put
\(J=K\cap gLg^{-1}\). The basic pullback translates the \(L\)-fixed
vector by \(g\) and regards it as \(J\)-fixed. The trace from \(J\) to \(K\)
sums over \(K/J\). These are the same cosets and the same summands as
in the double-coset operator. The equality is
`heckeOperator_eq_trace_comp_right`.

If \(W\) is a compact open refinement of \(J\), the pullback into the
\(W\)-fixed vectors factors through \(J\). The trace from \(W\) to \(K\)
also factors through \(J\). Trace from \(W\) to \(J\) after inclusion
is multiplication by the degree \([J:W]\).
`heckeOperator_trace_comp_refinement` thus gives the original
double-coset operator times \([J:W]\). The calculation uses the existing
trace and translation identities of `LevelHeckeCompose`.
