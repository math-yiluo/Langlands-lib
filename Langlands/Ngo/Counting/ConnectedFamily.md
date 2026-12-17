# Connected families of automorphisms

Let \(X\) and \(T\) be separated schemes of finite type over an
algebraically closed field of positive characteristic different from
the prime \(\ell\), with \(T\) connected. Write \(j_t:X\to T\times X\)
for `familyInclusion X t`, the map \(x\mapsto(t,x)\).

`ConnectedFamilyStatement` concerns an automorphism \(h\) of
\(T\times X\) preserving the first projection. If \(s,t\) are rational
points of \(T\) and \(f,g\) are automorphisms of \(X\) with
\[
 h\circ j_s=j_s\circ f,\qquad h\circ j_t=j_t\circ g,
\]
then \(f^*=g^*\) on \(H^i_c(X,\overline{\mathbf Q}_\ell)\) for every
integer \(i\). These maps are the proper pullbacks `compactMap`.
Neither parameter space nor fibre needs to be proper.

This is an internal generalization of the connected group argument in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.1.6.
For the projection \(a:T\times X\to T\), base change identifies the
cohomology sheaves of \(Ra_!\overline{\mathbf Q}_\ell\) with constant
sheaves. The family induces endomorphisms of those sheaves, whose
values on fibres are independent of the point on a connected base.
For a connected group one takes \(h(t,x)=(t,t\cdot x)\) and compares
each translation with the fibre over the identity.
