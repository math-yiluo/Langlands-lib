# The central character convention for central translates

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, p. 16. For
\(z\in Z(G)_{V,o}\) Arthur sets \(f_z(x)=f(zx)\) and
\(I_{z,\rm unip}(f,S)=I_{\rm unip}(f_z,S)\), and he sums over the classes
\(z\in Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\). Suppose \(w\in Z(G)_{V,o}\) acts on a
component of \(G_V\) by an element \(c\in Z_V\). Then the
\(\zeta_V^{-1}\)-equivariance of tests gives \(f_{zw}=\zeta_V(c)^{-1}f_z\) on
that component. So Arthur's definition on classes needs \(\zeta_V(c)=1\) for
all such \(w\) and \(c\).

`CentralCharacterConventionStatement` states that this holds when \(\zeta\)
is trivial on the bounded elements of \(Z(F_v)\) at every place
\(v\notin V\). For every global K-group \(G\) with centre `Q`, central
induced torus `Z`, automorphic character `ζ` of `Z` and finite set of places
\(V\), the hypothesis `ζ.TrivialOnBoundedOutside V` implies
`Q.TrivialOnTorusKernel Z V ζ`. Both conditions, the kernel
`GlobalCentre.torusKernel` and the consequences for the translates
(`GlobalCentre.translateTest_eq_of_mk_eq`, `GlobalCentre.classTranslate_mk`)
are in `Langlands.Stabilization.Geometric.CentralTranslates`.

The hypothesis is the part of Arthur's assumption
\(V\supseteq V_{\rm ram}(G,\zeta)\) that is used. At a place \(v\notin V\)
the torus \(Z_v\) and the character \(\zeta_v\) are unramified. So
\(\zeta_v\) is trivial on \(Z(\mathfrak o_v)\), which is the maximal compact
subgroup of \(Z(F_v)\).

The expected argument is as follows. Let \(w\) be in the kernel, acting on
the component \(j\) by \(c\in Z_V\). At each \(v\in V\) the local images of
\(w\) and \(c\) in the centre of the local component agree, because the
embedding of the local centre is injective. Since \(Z\) is a closed subgroup
of the centre, a rational central element whose image at one place lies in
\(Z\) is a rational point of \(Z\). Hence \(w\) comes from a point
\(w_0\in Z(F)\) with \(w_{0,v}=c_v\) for \(v\in V\). The point \(w_0\) is
bounded at every \(v\notin V\), because \(w\) is, and \(Z_v\) is closed in
each local component. Since \(\zeta\) is trivial on \(Z(F)\) and continuous,
\(1=\zeta(w_0)=\zeta_V(c)\prod_{v\notin V}\zeta_v(w_{0,v})=\zeta_V(c)\).
