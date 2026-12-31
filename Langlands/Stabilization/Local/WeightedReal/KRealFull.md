# The full-Levi invariant integral on a real K-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.3, p. 474, defines the invariant integral by the recursion
\[
 I^{\tilde G}_{\tilde M}(\gamma,f)=J^{\tilde G}_{\tilde M}(\gamma,f)
 -\sum_{\tilde L\in\mathcal L(\tilde M),\ \tilde L\ne\tilde G}
 I^{\tilde L}_{\tilde M}(\gamma,\phi_{\tilde L}(f)).
\]
For the full Levi the sum is empty. The local definition on p. 475 uses
an ordinary representative near the semisimple class of the support.
The first sentence of V.1.10, p. 489, applies this construction to
K-spaces. The comparison by regular generators below specializes the
argument of V.1.11, pp. 489–490, equations (1)–(4).

`kFullClasses` ranges over the geometric classes of all semisimple points.
By definition, `mem_kFullClasses` tests semisimplicity and `K.Conjugate`
across the K-space. This is a choice of support for the full-Levi
evaluation argument, which works on an entire geometric class even
when it contains several classes for (st1). The finer distribution
space of each representative embeds by `KOrbital.atStableClass_le_atGeometricClass`.
A class may occur several times. `kFullGeom` is the span of the spaces of
geometric distributions over these classes. For the full Levi each
centralizer agrees with its ambient counterpart, so there is no further
equisingularity restriction. `kFullInvariant` is the invariant quotient
pairing on this span. On pure tensors it is
\[
 I^{K\tilde G}_{K\tilde G}(d\otimes m,f\otimes n)=m(n)\,d(f),
\]
where \(n\) is in the common K-space measure line and \(m\) is in its dual.

`KRealFullStatement` asserts the following consequences.

* The strongly regular indices cover the family in the sense of
  `kRegularCover`, and their span lies in `kFullGeom`.
* For a fixed measured test the pairing is locally represented by its
  regular values. Among functionals admitting local representatives in
  the sense of `kRepresents`, it is uniquely characterized by agreement
  on each single regular evaluation tensored with the dual coordinate
  taking the value one on `KOrbital.vector`.
* For each strongly regular \(p\) in component \(i\), its evaluation
  gives a distribution \(d\) in this span. For any full-Levi coordinates
  `X` the subgroup Haar measure can be chosen so that its pushforward
  agrees with the prescribed neutral centralizer measure. Then the pairing
  at \(d\otimes m\) on a projected tuple of compact smooth tests tensor
  \(n\) is \(m(n)\) times either `weightedJ` or `arthurJ` at \(p,f_i\).
  These are the limits in II.1.5(1), p. 194 and II.1.2(2), p. 186, with
  the square root of the discriminant and the neutral quotient normalization
  of `RealFullRegular`.

This is the invariant full-Levi case. The comparison applies to any
locally represented functional and does not construct an endoscopic
transfer or assert the identity of V.1.10.
