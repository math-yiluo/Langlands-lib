# Torsors from cocycles on fppf covers of an arbitrary base

Let \(G\) be a group scheme over a scheme \(S\), let \(U\) be an object over
\(S\), and let \(\xi\) be a `Cocycle G U`: points \(\xi(a,b)\) of \(G\) for
pairs of points \(a,b\) of \(U\), natural in the test object and satisfying
the cocycle identity. The main result `CocycleFppfDescent.exists_torsor`
assumes that \(U\to S\) is flat, surjective and locally of finite
presentation and that \(G\) is affine and smooth over \(S\). It gives an fppf
torsor \(P\) under \(G\) with a section \(u\) over \(U\) such that
\(\xi(a,b)\cdot u(b)=u(a)\) for all points \(a,b\) of \(U\). The base \(S\)
need not be affine.

## The sheaf of families

A `Family` over an object \(T\) assigns to points \(t\) of \(T\) and \(a\)
of \(U\) over a common test object a point \(\mathrm{val}(t,a)\) of \(G\).
The assignment is natural and satisfies
\(\mathrm{val}(t,a)=\mathrm{val}(t,b)\,\xi(b,a)\). One should think of
\(\mathrm{val}(t,a)\) as the group element carrying the image of \(a\) in
the glued torsor to \(t\).

* `sections` is the presheaf of families on the slice over \(S\), and
  `isSheaf` proves that it is a sheaf for the fppf topology. To glue
  compatible families on a covering sieve of \(T\), each value
  \(\mathrm{val}(t,a)\) is glued as a point of \(G\) from the values of the
  local families on the pullback of the sieve. This uses that the fppf
  topology is subcanonical.
* `point c` is the family of a point \(c\) of \(U\), with value
  \(\xi(c,a)\) at \(a\).
* `act` translates a family on the left by a point of \(G\).
  `act_simplyTransitive` shows that any two families over \(T\) differ by a
  unique point of \(G\) over \(T\). The quotient of two families is defined
  over \(T\times U\) and descends to \(T\) along the fppf cover
  \(T\times U\to T\). `action` packages this as a `PresheafTorsor.Action`.

## Local models and gluing

For a morphism \(j:V\to S\), `restricted` is the presheaf of families on the
slice over \(V\), with the action `restrictedAction` of the base change of
\(G\). It is an fppf sheaf by `restricted_isSheaf`.

`localModel` treats affine \(V\). The pullback of \(U\) to \(V\) has an
affine refinement \(C\to V\) by `FppfAffineModel.exists_affine_refinement`.
The point family of the map \(C\to U\) is a section of the restricted
presheaf over \(C\), so `FppfAffineModel.smoothAffineModel` gives a smooth
affine surjective model of the restricted presheaf.

`exists_torsor` glues the local models over the affine open cover of \(S\)
with `PresheafTorsor.SmoothAffineModel.zariskiGlue`. The Zariski sheaf
condition follows from the fppf one. The glued model is a torsor \(P\), and
the section \(u\) corresponds to the point family of the identity of \(U\).
The identity \(\xi(a,b)\cdot u(b)=u(a)\) reduces, through the
representation, to the cocycle identity of \(\xi\).
