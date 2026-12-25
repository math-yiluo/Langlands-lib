# Exactness of the adelic triangle on representatives

`Langlands.Stabilization.Descent.tamagawaTriangle` proves
`Langlands.Stabilization.Descent.TamagawaTriangleStatement`, the exactness
and kernel identification of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.14, pp. 910–911, by direct
calculation with total cocycles of the complexes in
`Langlands.Stabilization.Descent.TamagawaTriangle`. Write \(\partial\) for
the Galois coboundary, \(f\) for the map from the first stable torus to
\(T_{\rm sc}\), and \(r,v\) for the maps \(T_{\rm sc}\to T\to V\). A total
cocycle of a pair in degrees \(-2,-1\) is written \((a,b)\), its trivial
last entry omitted, and the total boundary of \((u,w)\) there is
\((\partial u, f(u)\,\partial w)\) for the pair's differential \(f\).

The private lemma `ker_iff_boundary` says that the class of a cocycle lies
in the kernel of an induced map exactly when the image cocycle is a total
boundary. The three steps below use it.

* `stable_to_ker` (uses the vanishing hypothesis `VanishesTwo`). For a
  stable cocycle \((a,b,c)\), write \(a=\partial u\). Its image
  \((fa,vb)\) in the covering pair is the boundary of \((fu,c)\), since
  \(vrf=1\) and \(\partial c=vb\).
* `ker_to_stable` (uses `DiscreteAction`, so that the boundary of a
  locally constant cochain is a continuous cocycle). Suppose the image
  \((a,vb)\) of an ambient cocycle \((a,b)\) is the boundary of \((u,w)\).
  Divide \((a,b)\) by the boundary of \((u,1)\), which does not change its
  class. This gives \((1,b/(ru))\) with \(v(b/(ru))=\partial w\), so
  \((1,b/(ru),w)\) is a stable cocycle mapping to it.
* `cover_exact`. The image \((ra,vb)\) of an ambient cocycle \((a,b)\) on
  the last pair is the boundary of \((b,1)\), since \(\partial b=ra\). If
  a covering cocycle \((a,c)\) maps to the boundary of \((u,w)\), then
  \(\partial u=ra\), so \((a,u)\) is an ambient cocycle, and the quotient
  of \((a,c)\) by its image \((a,vu)\) is the boundary of \((1,w)\).

The first two steps give the equality of the stable image with the kernel
of `toCover`, and the third the equality of the image of `toCover` with
the kernel of `toTorus`. The isomorphism is the composite of
`QuotientGroup.quotientMulEquivOfEq` for the first equality, the first
isomorphism theorem `QuotientGroup.quotientKerEquivRange` for
`(toCover R).onH0`, and `MulEquiv.subgroupCongr` for the second equality.
On the class of a representative it acts by \((1,v)\), which holds by
definition.
