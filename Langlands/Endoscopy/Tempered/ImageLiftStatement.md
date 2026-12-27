# Lifting a group image to the simply connected cover

`Langlands.Endoscopy.Tempered.ImageLiftStatement` is an auxiliary result for comparing ordinary group and Lie algebra transfer in the character expansion of AGIKMS, Appendix D.4, pp. 188–189.

Let \(K\) be a separable closure of a characteristic-zero field \(F\). Take an ordinary context for affine groups \(G,S,H\) locally of finite type over \(F\), with \(S,H\) connected reductive. Write \(\psi\) for the inner twist on geometric points and \(p\) for the specified cover map into \(S\).

For \(h\in H(F)\) and \(g\in G(F)\), the group image condition `IsImage` for the context is equivalent to the existence of maximal tori \(j:Y\to H\), \(k:Z\to S\), an admissible isomorphism \(a:Y\to Z\), a point \(u\in Y(F)\), and a geometric point \(r\) of the simply connected cover such that
\[
 j(u)=h,\qquad p(r)\psi(g)p(r)^{-1}=k(a(u)).
\]
The second equality uses the scalar extensions to \(K\). No regularity assumption on these elements is required.
