# Compatibility of prescribed lifts

Let $F$ be any field with separable closure $K$. For a homomorphism
$f:G\to H$, take z-extensions $p:U\to G$ and $q:V\to H$. In particular
$G$ and $H$ are connected reductive. Write $H^1$ for `SchemeH1 F K`, the
cohomology classes admitting locally constant representatives on
$\operatorname{Gal}(K/F)$.

`ZExtensionRefinementStatement` supposes that $x\in H^1(U)$ and $y\in H^1(V)$
satisfy $f_* p_* x = q_* y$. It asserts the existence of a z-extension
$e:W\to G$ and homomorphisms $r:W\to U$ and $s:W\to V$ with
$p r = e$ and $q s = f e$, together with a class $a\in H^1(W)$ such that
$r_* a = x$ and $s_* a = y$. In particular the identity morphism permits
comparison of any two lifts of the same class.

This statement builds on the diagram in
`Langlands.GroupScheme.ZExtensionMorphismDominationStatement`. It is motivated
by the fibre products in the proof of Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), Theorem 1.2, p. 369. The argument there
uses normal homomorphisms and the field convention on p. 368 assumes
characteristic zero. This formulation concerns arbitrary homomorphisms and
arbitrary characteristic. The reason to expect it is that the element of
$H(K)$ witnessing equality of the classes lifts to $V(K)$ by smoothness and
surjectivity of $q$ over the separably closed field. One can therefore change
a representative of $y$ so the projected cocycles agree pointwise, and pair
it with a representative of $x$ on $U\times_H V$. The assertion here does
not require a choice of such a witness in its input.
