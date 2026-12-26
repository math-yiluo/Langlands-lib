# Proof of the common regular ray criterion

`meromorphicChambers` proves `MeromorphicChambersStatement` in every
combination of universes. The argument reduces each chamber to
`WeakRayStatement`, proved by `weakRay` in `WeakRayProof`, and then picks
one direction that serves all chambers at once and is regular for the
chamber denominators. It has three steps.

Fix the data of the statement: the root set \(R\), the Levi space \(a\),
the linear homeomorphisms \(e:a^*\to\mathbb R^n\) and
\(C:\mathbb C^n\to Z\), the base point \(\nu\in Z\), and for each
chamber \(S\in\) `parabolics R a` the weakly meromorphic function
\(F_S:Z\to Y_S\), the map \(L_S:Y_S\to V\), the scalar \(p_S\) and the
set \(D_S\) of exceptional loci.

## 1. Pullback in complex coordinates

Let \(q:\mathbb C^n\to Z\) be the complex affine homeomorphism
\(q(z)=\nu+C(z)\). It is holomorphic, being a constant plus a continuous
complex linear map. For each chamber put

\[
 G_S=L_S\circ F_S\circ q:\mathbb C^n\to V,\qquad
 U_S=q^{-1}\big((\textstyle\bigcup D_S)^c\big).
\]

First, `IsMeromorphicOn.continuousLinearMap_comp` makes \(L_S\circ F_S\)
meromorphic on \((\bigcup D_S)^c\) with values in the Banach space \(V\),
with the same domain and the same local denominators. The private lemma
`MeromorphicChambers.pullback` then shows that a function \(f\)
meromorphic on an open dense \(U\subseteq Z\) pulls back along any
holomorphic homeomorphism \(q:\mathbb C^n\to Z\). Let \(z\in\mathbb C^n\)
and let \(g\,f=h\) on \(U\cap W\) be a local quotient at \(q(z)\), as
`IsMeromorphicOn` provides:

* the domain \(q^{-1}(U)\) is open since \(q\) is continuous, and dense
  since \(q\) is an open map;
* each scalar test \(\mu\circ f\circ q\), and each local denominator
  \(g\circ q\) and numerator test \(\mu\circ h\circ q\), is holomorphic
  by the chain rule;
* the open connected neighbourhood \(W\) of the local quotient at
  \(q(z)\) is replaced by its preimage under \(q\), which contains \(z\),
  is open by continuity of \(q\), and is connected because it is the
  image of \(W\) under the continuous inverse of \(q\);
* a point \(x\in W\) with \(g(x)\ne0\) gives the point of the preimage
  sent to \(x\) by \(q\), where \(g\circ q\) is nonzero, and the identity \(g\,f=h\) on \(U\cap W\)
  becomes \((g\circ q)(f\circ q)=h\circ q\) on \(q^{-1}(U\cap W)\).

So \(G_S\) is meromorphic on \(U_S\) in the sense of `IsMeromorphicOn`
on \(\mathbb C^n\).

## 2. A local divisor at the origin

The private lemma `MeromorphicChambers.divisor` proves
`HasLocalDivisor` \(U_S\). Write each exceptional set as the zero locus
\(d=\{f_d=0\}\) of an entire function \(f_d\) (the second part of
`LocallyFiniteDivisors`). By local finiteness, some neighbourhood \(N\)
of \(q(0)\) meets only a finite set \(T\subseteq D_S\) of the exceptional
sets. By continuity of \(q\) there is a ball \(B=B(0,r)\) with
\(q(B)\subseteq N\). On \(B\) take the divisor

\[
 b(z)=\prod_{d\in T} f_d(q(z)).
\]

* \(B\) is open, convex (hence preconnected) and contains \(0\).
* \(b\) is holomorphic: it is a finite product of compositions of entire
  functions with \(q\).
* \(b\) is nonzero somewhere on \(B\): the domain
  \((\bigcup D_S)^c\) is dense by the meromorphy hypothesis, so its
  pullback is dense and meets \(B\) at some \(z\). There \(q(z)\) lies in
  no exceptional set, so no factor \(f_d(q(z))\) vanishes.
* If \(z\in B\) and \(b(z)\ne0\), then \(z\in U_S\): were \(q(z)\in d\)
  for some \(d\in D_S\), then \(d\) would meet \(N\) at \(q(z)\), so
  \(d\in T\) and the factor \(f_d(q(z))\) would vanish.

## 3. Choice of a common regular ray

For each chamber \(S\) the second part of `weakRay`, applied to \(G_S\),
\(U_S\) and the local divisor of step 2, gives an open dense set
\(A_S\subseteq\mathbb R^n\). For \(y\in A_S\) the punctured real germ
\(t\mapsto iyt\) eventually lies in \(U_S\), and
\(t\mapsto G_S(i t y)\) is meromorphic in norm at \(t=0\).

There are finitely many chambers, so \(A=\bigcap_S A_S\) is open and dense.
Since \(e\) is a homeomorphism, \(e^{-1}(A)\) is open and dense in \(a^*\).
The set `BanachWeight.regular R a` of \(\Lambda\) at which every chamber
denominator \(\theta_S(\Lambda)\) is nonzero is dense by
`dense_theta_domain`. A dense set meets an open dense set in a dense, hence
nonempty, set. Choose \(\xi\) in `BanachWeight.regular R a` with
\(e(\xi)\in A\). Then for every chamber put

\[
 c_S(t)=p_S(t\xi)\,L_S\big(F_S(\nu+C(i\,t\,e(\xi)))\big)
       =p_S(t\xi)\,G_S\big(i\,t\,e(\xi)\big).
\]

* Meromorphy. The map \(t\mapsto t\xi\) is real linear, so
  \(t\mapsto p_S(t\xi)\) is real analytic at \(0\) because \(p_S\) is
  analytic at \(0\). An analytic scalar times a norm-meromorphic vector
  germ is meromorphic, so \(c_S\) is meromorphic at \(0\).
* Agreement on each compact type. Fix \(i\) and a chamber \(S\). The
  hypothesis holds for all \(\Lambda\) in a neighbourhood of \(0\) in
  \(a^*\). Since \(t\xi\to0\) as \(t\to0\), it holds for \(\Lambda=t\xi\)
  for all small \(t\ne0\). Linearity of \(e\) gives
  \(e(t\xi)=t\,e(\xi)\), so the point \(\eta(t\xi)\) of the hypothesis is
  \(\nu+C(i\,t\,e(\xi))\). As \(e(\xi)\in A_S\), this point avoids
  \(\bigcup D_S\) for all small \(t\ne0\). Hence
  \(\ell_i(c_S(t))=B_{i,S}(t\xi)\,\ell_i(x)\) on a punctured neighbourhood
  of \(0\). The neighbourhood may depend on \(S\). Intersecting the
  finitely many neighbourhoods (`eventually_all_finset`) gives one
  punctured neighbourhood on which the identity holds for all chambers
  simultaneously.

These are the requirements of `HasRayValues R a ℓ B x`. The direction
\(\xi\) depends only on the chambers, not on the compact type \(i\); the
punctured neighbourhood may depend on \(i\).
