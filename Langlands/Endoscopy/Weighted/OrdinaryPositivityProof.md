# Positivity of ordinary heights from extremal lines: proof

`Langlands.Endoscopy.Weighted.Unramified.ordinaryPositivity` proves
`OrdinaryPositivityStatement` from [OrdinaryPositivity](OrdinaryPositivity.md),
with all of its binders and in the universes `t e d y w z` of the statement.
The statement page gives the sources: the extremal vector method of Arthur,
*The local behaviour of weighted orbital integrals*, §3, applied to the
modified weights of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5. The proof uses two results of the Library:

- `iwasawaVertices` (the statement `IwasawaVerticesStatement` of
  [IwasawaVertices](CentralProjection/IwasawaVertices.md)), only its first
  clause: for an element \(p\) of the parabolic \(P_S\) of an Iwasawa family
  and \(k\) in its compact open subgroup \(K\), the raw height of \(pk\) at
  \(S\) is \(\pi(-h(m_S(p)))\), where \(m_S\) is the Levi projection `A.proj S`
  and \(h\) is `localHeight`;
- `Langlands.HarmonicAnalysis.haarAbsoluteValueComparison` (the statement
  `HaarAbsoluteValueComparisonStatement` of
  [HaarAbsoluteValueComparison](../../HarmonicAnalysis/HaarAbsoluteValueComparison.md)):
  the residue-normalized absolute value equals \(\lVert x\rVert^{r}\) for some
  \(r>0\) and the norm `LocalGalois.localNormedField`.

## Notation

Let \(A\) be an Iwasawa family on \(D\) indexed by the chambers
`parabolics R a`, with inclusion \(\iota\) of the Levi points, parabolics
\(P_S\), projections \(m_S:P_S\to M(F)\) and compact open \(K\). Write
\(H_S(g)\) for `ordinaryHeight A π g S`, which is minus the raw height. Every
\(g\in D\) factors as \(g=pk\) with \(p\in P_S\) and \(k\in K\) (the field
`factor`), and \(m_S(\iota(m))=m\) (the field `retract`).

## Heights of products

The private lemmas of the section `Heights` record four consequences of the
vertex clause.

1. `ordinaryHeight_mul_compact`: \(H_S(pk)=\pi(h(m_S(p)))\) for \(p\in P_S\)
   and \(k\in K\). The vertex clause is applied with the family \(A\), the
   reference chamber \(S\), the volume measure of the inner product space
   `a` with its Borel structure, the projection \(\pi\) and the trivial
   subgroup; only its first clause is used.
2. `ordinaryHeight_mul_par`: \(H_S(px)=\pi(h(m_S(p)))+H_S(x)\) for
   \(p\in P_S\). Write \(x=qk\); then \(px=(pq)k\), and \(m_S\) and \(h\) are
   homomorphisms.
3. `ordinaryHeight_mul_right`: \(H(xk)=H(x)\) for \(k\in K\), at every index
   (outside the chambers both sides are zero). Write \(x=qu\) at the chamber;
   then \(xk=q(uk)\) with \(uk\in K\).
4. `exists_kernel_height_sub`: for chambers \(P,Q\) and \(g\in D\) there is
   \(n\in P_Q\) with \(m_Q(n)=1\) and \(H_Q(g)-H_P(g)=-H_P(n)\). Write
   \(g=qk\) with \(q\in P_Q\), put \(m=m_Q(q)\) and \(n=\iota(m)^{-1}q\). Then
   \(m_Q(n)=1\), \(H_Q(g)=\pi(h(m))\) by (1), and by (3) and (2), applied to
   \(\iota(m)\in P_P\) with \(m_P(\iota(m))=m\),
   \(H_P(g)=H_P(\iota(m)n)=\pi(h(m))+H_P(n)\).

## Evaluating a line norm

`exp_weight_eq_norm` is the first assertion of the statement. Let
\((\mu,\rho,u)\) be an `IwasawaLine` for \(P\) with character \(\chi\), and
\(s>0\) with \(|x|_F=\lVert x\rVert^s\). Write \(g=pk\). By (1) and the
compatibility \(\mu(\pi h')=h'(\chi)\),
\[
 -\mu(H_P(g))=-h(m_P(p))(\chi)=h(m_P(p^{-1}))(\chi),
\]
and `exp_localHeight` identifies the exponential of the right side with
\(|\chi(m_P(p^{-1}))|_F=\lVert\chi(m_P(p^{-1}))\rVert^s\). Taking the
\(1/s\) power, \(\exp(-\mu(H_P(g))/s)=\lVert\chi(m_P(p^{-1}))\rVert\). On the
other side
\(\rho(g^{-1})u=\rho(k^{-1})\rho(p^{-1})u=\chi(m_P(p^{-1}))\,\rho(k^{-1})u\),
and \(\lVert\rho(k^{-1})u\rVert=1\) since \(k^{-1}\in K\).

## Positivity

`isPositiveOrthogonalSet_neg_ordinaryHeight` proves that \((-H_S(g))_S\) is a
positive orthogonal set when `SeparatingLines A π` holds. The exponent \(s\) is
the one supplied by `haarAbsoluteValueComparison`. Let \(P,Q\) be adjacent
along \(v\), and take the line \((\mu,\rho,u)\) for \(P\) with \(\mu(v)>0\) and
the coordinate \(i\) with \(\lVert u_i\rVert=1\) fixed by the kernel of
\(m_Q\). Put \(x=H_Q(g)-H_P(g)\); the goal is \(x=cv\) with \(c\geq 0\).

- Sign. Take \(n\) from (4). Since \(m_Q(n^{-1})=1\), the coordinate \(i\) of
  \(\rho(n^{-1})u\) is \(u_i\), so the sup norm gives
  \(\lVert\rho(n^{-1})u\rVert\geq 1\). By the line norm evaluation at \(n\),
  \(\exp(-\mu(H_P(n))/s)\geq 1\), hence \(\mu(x)=-\mu(H_P(n))\geq 0\).
- Direction. Put \(c=\mu(x)/\mu(v)\geq 0\). Then \(\mu(x-cv)=0\). For a weight
  \(\nu\) with \(\nu(v)=0\) realized by a line common to \(P\) and \(Q\), the
  line norm evaluation at both chambers gives
  \(\exp(-\nu(H_P(g))/s)=\lVert\sigma(g^{-1})w\rVert=\exp(-\nu(H_Q(g))/s)\), so
  \(\nu(x)=0\) and \(\nu(x-cv)=0\). The separation clause of
  `SeparatingLines` gives \(x-cv=0\).

## Height identities for a chart

For a chart \(J\) whose compact subgroup lies in \(K\), whose Levi lands in
the image of \(\iota\) and whose radical consists of elements of \(P_P\)
killed by \(m_P\), the fields of `IwasawaHeights J R a P (ordinaryHeight A π)`
are proved as follows.

- `valid` is the membership of \(P\) in the chambers, and `positive` is the
  previous section.
- `continuous`: for \(x\in gK\), (3) gives \(H_S(x)=H_S(g)\). As \(K\) is open
  and left translation by \(g^{-1}\) is continuous, each \(H_S\) is locally
  constant, hence continuous.
- `zero`: a radical element \(n\) equals some \(p\in P_P\) with
  \(m_P(p)=1\), and \(H_P(p\cdot 1)=\pi(h(1))=0\) by (1).
- `left`: for a Levi element \(l\), write \(J.i(l)=\iota(m)\). By (2) and
  `retract`, \(H_S(\iota(m)g)=\pi(h(m))+H_S(g)\) at every chamber \(S\), with
  the translation \(z=\pi(h(m))\) independent of \(S\) and \(g\).
- `right`: (3), since \(J.K\leq K\).
