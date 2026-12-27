# Exponentiation of an ordinary Lie transfer diagram

`Langlands.Endoscopy.Tempered.ToralImageStatement` gives a step in comparing transfer near the identity with Lie algebra transfer for the local character expansion used in AGIKMS, Appendix D.4, pp. 188–189.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a connected reductive affine group locally of finite type. Suppose $x$ in its rational Lie algebra and $g$ in $G(F)$ satisfy `IsLieExponential`. Given a regular chart $X$ for $x$, write $i_X:T_X\to G$ for the maximal torus representing the centralizer of $x$ and $t_X$ for the coordinate of $x$ in its Lie algebra. `ChartRows.TorusPair X t g` says that $t\in T_X(F)$ is an exponential of $t_X$ with $i_X(t)=g$.

The first assertion gives such a $t$. Over the separable closure the elements commuting with $g$ are exactly the points of this torus in $G$, so $g$ is strongly regular.

The second assertion concerns an ordinary context for $G,S,H$ over an extension $K/F$, where $S$ and $H$ are also affine and locally of finite type and $H$ is connected reductive. Suppose an ordinary Lie diagram relates $y$ in the Lie algebra of $H$ to $x$ and let $h,g$ be their respective rational exponentials. The coordinates $u,t$ of $h,g$ map to a common point $v$ of the intermediate torus under the diagram isomorphisms. Each coordinate satisfies `TorusPair` in its chart, and the point of $S(F)$ given by $v$ is an exponential of the intermediate Lie element. Finally $h,g$, expressed as coefficient points, satisfy `TransferFactor.IsImage` for the pinned data and the inner twist of the context.
