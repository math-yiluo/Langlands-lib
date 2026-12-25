# The geometric class specified by a torus equation: proof

The theorem `Langlands.Endoscopy.Weighted.diagramGeometricClass` proves
`DiagramGeometricClassStatement` (module
`Langlands.Endoscopy.Weighted.DiagramGeometricClass`). Throughout,
\(\bar F\) is the separable closure of \(F\), all groups are groups of
\(\bar F\)-points, and \(t,u,s,\pi,\xi\) are the maps they induce on
\(\bar F\)-points. Conjugation in the twisted space is
`B.conj x p` \(=x^{-1}px\).

## Points over an extension field

The section `Points` collects facts about `diagramExtensionPoints` and
`affinePointsTarget` on \(K\)-points for a field extension \(K/F\):

- `basePoints_comp`, `diagramExtensionPoints_apply`: under
  `TransferFactor.basePoints`, composing a rational point of \(G_K\) with
  \(f\) is `diagramExtensionPoints f`.
- `diagramExtensionPoints_comp`, `diagramExtensionPoints_id`,
  `diagramExtensionPoints_inv_hom`: functoriality, so an isomorphism
  \(c\) of base-changed tori acts invertibly on points.
- `affinePointsTarget_eq_diagramExtensionPoints`: the base change of a
  homomorphism over \(F\) acts on \(K\)-points as the homomorphism itself
  (from `TransferFactor.basePoints_comp_baseChange`).
- `basePoints_symm_eq_sectionOver` and `conjugatesTori_points`: if
  `GeometricLie.ConjugatesTori K s t g c` holds, then
  \(t(c(a)) = g\,s(a)\,g^{-1}\) for every \(K\)-point \(a\). This
  evaluates the defining identity of morphisms at the rational point of
  \(S_K\) attached to \(a\), using
  `TransferFactor.basePoints_comp_baseChange_innerIso`.
- `affinePointsTarget_injective`: a closed subgroup is injective on
  points (a closed immersion is a monomorphism).
- `affinePointsTarget_comp`: composition acts by composition.
- `points_mul_comm`: points of a commutative group scheme commute
  (`isCommMonObj_iff_isMulCommutative`).

## Maximal tori are self-centralizing on separable-closure points

`mem_range_of_commute`: let \(H\) be connected reductive over a field
\(k\) with \(\bar k\) infinite, and \(u:U\to H\) a maximal torus. A point
\(x\in H(\bar k)\) that commutes with every \(u(z)\), \(z\in U(\bar k)\),
lies in \(u(U(\bar k))\). Proof: transport \(x\) to the rational point
\(y\) of \(H_{\bar k}\) by `TransferFactor.basePoints`; then \(y\)
commutes with the image of every rational point of \(U_{\bar k}\).
The torus \(U_{\bar k}\) is split
(`isSplitTorus_baseChange_separableClosure`), so
`TwistedFixedTranslationCentralizer.comp_innerIso_eq_of_commute` shows
that the inner automorphism of \(y\) fixes \(u_{\bar k}\), that is
\(y\in\) `centralizerPoints` \(u_{\bar k}\) (`mem_centralizerPoints`).
This lies in the torus centralizer (`centralizerPoints_le_torusCentralizer`).
The torus centralizer commutes with base change
(`torusCentralizer_baseChange`), and over \(k\) it equals the range of
\(u\) (`maximalTorusCentralizer`). By `SubgroupFunctor.range_baseChangeHom`,
\(y\) factors through \(u_{\bar k}\), and transporting back gives
\(x\in u(U(\bar k))\). `infinite_separableClosure` supplies the
infiniteness in characteristic zero.

## The orbit argument on abstract groups

The section `Abstract` works with plain groups \(G,H,T,U,C\), a twisted
space with a point \(d\) satisfying \(dg=\theta(g)d\), and homomorphisms
\(t:T\to G\), \(u:U\to H\), \(\xi:T\to U\), \(\alpha:T\to T\),
\(v:C\to G\).

- `conj_left`: \(x^{-1}(g d)x = (x^{-1}g\,\theta(x))\,d\).
- `left_conj`: \(x\cdot(g^{-1}pg) = g^{-1}\big((gxg^{-1})p\big)g\).
- `conj_mem_range`: if \(\gamma = h_1u(\xi a_1)h_1^{-1} =
  h_2u(\xi a_2)h_2^{-1}\), \(U\) is commutative and the centralizer
  \(Z(\gamma)\) is commutative, then \(h_2^{-1}h_1\) conjugates
  \(u(U)\) into \(u(U)\). Indeed \(h_1u(U)h_1^{-1}\) and
  \(h_2u(U)h_2^{-1}\) lie in \(Z(\gamma)\), so they commute with each
  other. Hence \(h_2^{-1}h_1u(z)h_1^{-1}h_2\) commutes with \(u(U)\) and
  lies in \(u(U)\) by self-centralization.
- `pair_iff`: assume \(T,U\) commutative, \(\theta t = t\alpha\),
  \(\theta v = v\), \(u\) injective and self-centralizing,
  \(\ker\xi = \{y\,\alpha(y)^{-1}\}\), and the lifting property of
  `DiagramWeylComparison.lift`. If \(Z(\gamma)\) is commutative and
  \(\delta_0 = g_0^{-1}(t(a_0)d)g_0\) with
  \(\gamma = h_0u(\xi a_0)h_0^{-1}\), then \(\delta\) satisfies the
  equation iff \(\delta\) is conjugate to \(\delta_0\).
  Reverse direction: \(x^{-1}\delta_0x\) is a solution with
  \(g_0x\) in place of \(g_0\) (`TwistedSpace.conj_mul`).
  Forward direction: given a solution \((a,g,h)\) for \(\delta\), put
  \(y=h^{-1}h_0\). Applying `conj_mem_range` both ways gives
  \(y\,u(U)\,y^{-1} = u(U)\), so the lifting property yields \(n\in C\)
  and \(w\in\operatorname{Aut}T\) with \(t(w x) = v(n)t(x)v(n)^{-1}\)
  and \(y\,u(\xi x)\,y^{-1} = u(\xi(wx))\). Since
  \(y\,u(\xi a_0)\,y^{-1} = u(\xi a)\), injectivity of \(u\) gives
  \(\xi((wa_0)^{-1}a)=1\), hence \(a = w(a_0)\,z\,\alpha(z)^{-1}\).
  With \(m=v(n)\), using \(\theta(m)=m\), \(\theta(t z)=t(\alpha z)\)
  and commutativity of \(t(T)\), `conj_left` gives
  \(t(a)d = (m^{-1}t(z)^{-1})^{-1}\big(t(a_0)d\big)(m^{-1}t(z)^{-1})\).
  Therefore \(\delta\) is the conjugate of \(\delta_0\) by
  \(g_0^{-1}m^{-1}t(z)^{-1}g\).

## The diagram

`geometricPair_iff` instantiates `pair_iff` with \(\theta\) the action of
`D.θ` on points (from `O.action`, through `TwistedSpace.ad`),
\(\theta t = t\alpha\) from `D.restrict`, \(\theta v = v\) from
`IsConnectedFixed.comp_eq` for `D.neutral`, injectivity of \(u\) from
the closed-subgroup part of `D.maxU`, self-centralization from
`mem_range_of_commute`, the kernel from `D.quotient`, and the lift from
`D.weyl.lift`. This is the first conjunct of the statement.

`unramified_base` proves the second conjunct. Write \(P\) for the pair
`Q.pair`, \(g'=v(P.g_0)\), \(h'\) for the image of \(P.h\) in \(H\),
\(\rho\), \(\nu\) for the coordinates of `Q.coordinate`, and \(\eta\) for
`Q.point.twist.base`.

- Existence: \(\pi\) is surjective on points (`P.quotient`), so some
  \(a\) has \(\pi(a)=ce^{-1}\).
- Fix \(a\) with \(\pi(a)e=c\). From `Q.point.transform`,
  \(\eta = g'^{-1}(t(\nu)d)g'\). By `left_conj` and
  `conjugatesTori_points` for `P.conjG`,
  \(s(a)\eta = g'^{-1}\big(t(c_P(a)\nu)d\big)g'\), where \(c_P\) is the
  isomorphism `P.c` on points.
- With \(a'=c_P(a)\nu\): by `P.compare` and functoriality,
  \(d_P(\pi a) = \xi(c_P a)\) (\(d_P\) the isomorphism `P.d` on
  points), and `Q.coordinate.image` gives \(\xi(\nu)=d_P(e)\). Hence
  \(\xi(a') = d_P(\pi(a)e) = d_P(c)\). By `conjugatesTori_points` for
  `P.conjH`, \(u(d_P c) = h'\,(b k)(c)\,h'^{-1}\), so
  \(\gamma = (hh'^{-1})\,u(\xi a')\,(hh'^{-1})^{-1}\). Thus \(s(a)\eta\)
  satisfies the equation with \((a', g', hh'^{-1})\).
- The set equality is then `geometricPair_iff` applied with
  \(\delta_0=s(a)\eta\), intersected with the Galois-fixed points;
  it matches the definition of `rationalGeometricClass` with \(M=\top\).
