# Evaluation and change of product coordinates

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2,
printed p. 117, the cap operation uses the action map on a product and
the Künneth isomorphism. For a proper family one can first compare the
two product presentations at the level of its pulled-back direct image.
`GeometricActionStatement` isolates this auxiliary step.

Work with separated schemes of finite type over a field of prime
characteristic different from $\ell$, and bounded constructible complexes
of $\overline{\mathbf Q}_\ell$-modules. Let $f:X\to S$ be proper and
$g:G\to S$ arbitrary. Put $A=g^*f_!\mathbf1_X$. For maps $p:Z\to G$,
$q:Z\to X$ satisfying $gp=fq$, `productEvaluation` is the composite
$$
e_q:p^*A \simeq q^*f^*f_!\mathbf1_X
    \longrightarrow q^*\mathbf1_X \simeq \mathbf1_Z .
$$
The middle arrow uses the counit for the proper map $f$.

If $(p,q)$ presents $Z$ as the fibre product, then for every complex
$B$ on $G$ the map
$$
\operatorname{Hom}(B,A) \longrightarrow
\operatorname{Hom}(p^*B,\mathbf1_Z),\qquad h\longmapsto e_q\circ p^*h
$$
is bijective. This follows by proper base change and adjunction for $p$.
For a second product presentation $(p,m)$, `IsGeometricAction` requires
$e_m\circ p^*a=e_q$. The statement asserts that there is a unique such
endomorphism $a$ of $A$ and that it is invertible. The two presentations
can be interchanged to obtain the inverse. This fixes the direction of
the change from projection to action coordinates before taking a trace.
