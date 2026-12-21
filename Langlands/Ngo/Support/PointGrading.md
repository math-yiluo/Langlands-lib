# Maps and linear duals at a geometric point

Let $K$ be separably closed of positive characteristic different from the prime $\ell$, and put $F=\overline{\mathbf Q}_\ell$. For a complex $Y$ on $\operatorname{Spec}K$ write $V_i(Y)=\operatorname{Hom}(\mathbf 1[i],Y)$. Its $F$-action comes from precomposition with shifted scalars. The indexing corresponds to cohomological degree $-i$.

`PointGradingStatement` assumes $P$ is bounded constructible. For **any** target $Y$ in the ambient derived category of coefficient modules, the function
$$
\operatorname{Hom}(P,Y)\longrightarrow\prod_{i\in\mathbf Z}\operatorname{Hom}_F(V_i(P),V_i(Y))
$$
induced by postcomposition is bijective. For each $i$, `pointEvaluation` sends $f:P\to\mathbf 1[i]$ to the functional taking $x$ to the scalar of $f\circ x$. The second assertion says this gives a bijection onto $V_i(P)^\vee$.

This is a derived input to the fibre calculations in Ngô, *Le lemme fondamental pour les algèbres de Lie*, pp. 117–118, §§7.4.1–7.4.4. The comparison uses the finite decomposition of the source into shifted units over a separably closed point. It concerns maps on the point and makes no assertion that maps over a varying base can be recovered from their fibres.
