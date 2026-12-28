# Ordinary diagrams in self-dual Cartan coordinates

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an
algebraic closure and $C$ an ordinary context for $G,S,H$. Take kernels
$P,R,Q$ for one additive character, compatible in the sense of $C$.

A `MeasuredDiagram` consists of a diagram through regular $x_i,y_i,z_i$
and linear isomorphisms
$$
 L_i\colon\mathfrak g_{x_i}\longrightarrow\mathfrak s_{z_i},\qquad
 M_i\colon\mathfrak h_{y_i}\longrightarrow\mathfrak s_{z_i}.
$$
They are induced by the inner and admissible torus identifications,
respectively. They send the self-dual centralizer measures of $P$ and $Q$
to that of $R$.

`MeasuredDiagramsStatement` gives a finite family of such diagrams.
For any ordinary data $D$ satisfying `OrdinaryGeometry C D` and
`OrdinaryComparison K D P Q`, and $y$ in the row set of $D$, $x$ is an
image of $y$ exactly when $x,y$ are regular and there exist an index $i$,
a vector $t\in\mathfrak s_{z_i}$ regular in $\mathfrak s$, and rational
elements $g\in G(F)$ and $h\in H(F)$ with
$$
 L_i^{-1}t=\operatorname{Ad}(g)x,\qquad
 M_i^{-1}t=\operatorname{Ad}(h)y .
$$
The family is chosen before $D$. Its members may parametrize overlapping
sets. This consequence of `DiagramParametersStatement` supplies the
measure comparison for ordinary Lie transfer in the argument of AGIKMS,
Appendix D.3, pp. 183–185.
