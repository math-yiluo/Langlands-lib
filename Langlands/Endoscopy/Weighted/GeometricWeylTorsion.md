# Torsion of geometric Weyl elements

This file states that, over a separable closure of a field of characteristic
zero, an element normalizing the points of a maximal torus of a connected
reductive group has a positive power in those points. It is the finiteness of
the Weyl group in the form used for the Frobenius equations of the weighted
endoscopy files, such as
[`DiagramWeylPeriodicStatement`](DiagramWeylPeriodic.md).

## Statement

`GeometricWeylTorsionStatement` asserts the following. Let $k$ be a field of
characteristic zero and $K$ its separable closure (`SeparableClosure k`). Let
$H$ be a connected reductive group over $k$ (`IsConnectedReductive H`) and
$t\colon T\to H$ a maximal torus (`IsMaximalTorus t`, with $T$ a commutative
group scheme over $k$). Let $U\subseteq H(K)$ be the image of $T(K)$ under $t$,
that is, the range of `affinePointsTarget T.toGrp t` at $K$. If $y\in H(K)$
satisfies $yUy^{-1}=U$ (written `U.map (MulAut.conj y).toMonoidHom = U`), then
$y^m\in U$ for some integer $m>0$.

## Mathematical content

Since $k$ has characteristic zero it is perfect, so $K$ is an algebraic closure
of $k$. After base change to $K$, $H_K$ is connected reductive and $T_K$ is a
maximal torus of $H_K$, and $H(K)=H_K(K)$, $T(K)=T_K(K)$.

1. **Finiteness of the Weyl group.** The quotient of the normalizer of $T_K$ in
   $H_K$ by its centralizer is a finite étale group scheme (Conrad, *Reductive
   group schemes* (2014), Theorem 2.3.1, with Proposition 2.1.2 and Lemma
   2.2.4). Because $T(K)$ is dense in $T_K$, the normalizer and centralizer of
   $U$ in $H(K)$ are the $K$-points of these group schemes, so the centralizer
   $Z_{H(K)}(U)$ has finite index in the normalizer $N_{H(K)}(U)$; this is
   `TorusWeylPointsFiniteStatement` in
   `Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement`. Hence, for
   $y\in N_{H(K)}(U)$, the image of $y$ in the finite group
   $N_{H(K)}(U)/Z_{H(K)}(U)$ has some order $m>0$, and $y^m$ centralizes $U$.
2. **Maximal tori are self-centralizing.** In a connected reductive group the
   centralizer of a maximal torus is the torus itself (Milne, *Algebraic
   Groups* (2017), Corollary 17.84; `MaximalTorusCentralizerStatement` in
   `Langlands.GroupScheme.Absolute.MaximalTorusCentralizerStatement`). Again by
   density of $T(K)$ in $T_K$, an element of $H(K)$ centralizing $U$ lies in
   $T_K(K)$, so $y^m\in U$.

## Origin

The statement is the elementwise form of the two facts above, specialized to
the separable closure of a field of characteristic zero, which is the
coefficient field of the geometric points used throughout the weighted
endoscopy files. This file states the theorem and does not prove it.
