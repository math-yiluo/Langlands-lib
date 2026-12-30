# Strong regularity under a z-extension

Let $p:G\to Q$ be a z-extension over a field $F$. The lemmas below give
the centralizer argument for uniqueness of a matching lift in Langlands
and Shelstad, *On the definition of transfer factors* (1987), §4.4, p. 33.

For a maximal torus $T\subseteq Q$, `preimage_maximal` realizes
$A=p^{-1}(T)$ as a maximal torus of $G$. The pullback is a central
extension of $T$ by the induced torus $\ker p$, so
`centralTorusExtensionStatement` makes it a torus. The projection
$A\to T$ is faithfully flat and affine. Thus
`torusCentralizer_comp_of_fpqc` identifies the centralizer in $Q$ of the
composite $A\to T\to Q$ with that of $T$. Mapping commutation relations
along $p$ now gives
$$
C_G(A)\subseteq p^{-1}(C_Q(T))=p^{-1}(T)=A,
$$
where the first equality uses `maximalTorusCentralizer`. The opposite
inclusion follows from commutativity, and self-centralization gives
maximality. This adapts the centralizer argument of
`SubgroupPreimage.isFibrewiseMaximalTorus_of_isRelativeTorus` to a field.

Suppose $x\in G(F)$ lifts the strongly regular point $g\in Q(F)$. Take
$T$ from the strong regularity witness. `regular_lift` identifies the
centralizer of $x$ on $K$-points with $A(K)$. Any point commuting with
$x$ projects to one commuting with $g$. Conversely, a point whose
projection commutes with $g$ belongs to $A(K)$, as does $x$, so they
commute.

In `eq_of_conj`, if $y\in G(K)$ conjugates $x$ to another rational lift
$x'$ in the same fibre, then $p(y)$ centralizes $g$. Hence $y$ centralizes
$x$, and injectivity of extension of scalars gives $x=x'$ over $F$.
