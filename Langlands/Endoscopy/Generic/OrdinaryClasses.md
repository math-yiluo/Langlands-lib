# Stable conjugacy and the two torus identifications

`OrdinaryClassesStatement` is a geometric step toward finiteness of the
ordinary Lie algebra image fibres in the transfer argument for AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3. The result is deduced from the definitions of the
diagrams and the differentials of their two identifications.

Take a field \(F\), an algebraically closed extension \(K\), and affine
group schemes \(G,S,H\) locally of finite type over \(F\). Fix an ordinary
context \(C\) with inner twist from \(G\) to \(S\) and pinned cocharacter
isomorphism \(\ell\) from the \(H\)-side to the \(S\)-side.

1. Given any two diagrams from \(y,y'\) to \(x,x'\) via \(z,z'\),
   respectively, \(x,x'\) are conjugate over \(K\) in the Lie algebra of
   \(G\) if and only if \(z,z'\) are conjugate over \(K\) in that of \(S\).
2. For each `C.ImageAt y z` there is an isomorphism \(a:T_H\to T_S\) of
   the pinned tori over \(K\) inducing \(\ell\), and a tangent vector \(t\)
   of \(T_H\) representing \(y\), such that \(da(t)\) represents \(z\).

`OnPin` says that after extension to \(K\) a group element conjugates the
rational Lie element to the image of the indicated tangent vector under
the pinned torus inclusion, using the Lie algebra base change equivalence.
The second assertion applies even when there is no lift to \(G\).
