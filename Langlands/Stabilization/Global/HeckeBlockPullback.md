# Spherical pullback and separation on symmetric tests

`HeckeBlockPullbackStatement` supplies the separating actions used in
[projection of a stable product identity](HeckeBlockProjection.md).
It uses the unramified pullback of Arthur, *The endoscopic
classification of representations*, §3.3, pp. 138–144, to treat the
proper terms of §3.4, pp. 149–151, (3.4.8)–(3.4.10). See also Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §4.3, pp. 94–96, (4.3.11)–(4.3.21).

## Pulling back double cosets

A `Pullback` sends global classes of \(Y\) to classes of \(Z\) by a
map \(q\). At a good place \(v\) it gives a finite linear combination
\(p_v(g)\) of double cosets on \(Y\) for each double coset of \(g\)
on \(Z\). For any representative \(a\) on \(Y\) and any representative
\(b\) of \(q([a])\), the defining relation holds almost everywhere,
simultaneously for all \(g\) at the place in question.

\[
   \lambda_{b_v}(g)=\sum_y p_v(g)(y)\lambda_{a_v}(y).
\]

`Pullback.single` obtains this identity from the graph of
[unramified transfer](HeckeTransfer.md) and its Satake formula.
The graph representatives and the given ones agree outside finitely
many places. For `Pullback.comp` choose a representative at the
intermediate group. First pull each ambient coset back to that group,
then pull the resulting finite sum back by linearity. The two
identities hold on a common cofinite set for the chosen families.

## Preservation of symmetry

Choose transversals \(r_y\) for the cosets \(zK_v\) of each supported
double coset. For the coefficients \(p=p_v(g)\), `Invariant` asks that

\[
  \sum_y p(y)\sum_{z\in r_y}\varphi(\sigma_v z)
    =\sum_y p(y)\sum_{z\in r_y}\varphi(z)
\]

for every right \(K_v\)-invariant function. For a symmetric test
\(f\) of level \(V\) with \(v\notin V\), take
\(\varphi(z)=f(\iota_v(z)^{-1}x)\), with \(\iota_v\) the single-place
inclusion. Left level invariance gives right invariance of \(\varphi\).
If \(x\) varies by the prescribed symmetry at \(v\), varying the
translating element at the same time restores the original value by
symmetry of \(f\). The displayed identity removes that change of the
translating element after summation. At a different coordinate every
summand is invariant separately. This proves `Invariant.preserves`.

## Distinguishing two images

`Compatible` requires the coset invariance and the eigenrelations for
the lower tensor coefficients on symmetric tests almost everywhere.
These are local transfer and spectral inputs. Suppose no admissible
spherical action distinguishes two level families. At almost every
place all the pulled double cosets are admissible by the preceding
argument. Their transforms therefore agree. The pullback identity
makes the two target evaluations equal on every double coset there.
Separation in the target spectrum gives equality of the target orbits
almost everywhere, hence equality of global images.

By contraposition there is a separating action whenever the images
differ. Together with the given splitting of each tensor and its
transferred label, this gives `Display` on any finite set. The
argument imposes no distinction within a fibre of \(q\).
