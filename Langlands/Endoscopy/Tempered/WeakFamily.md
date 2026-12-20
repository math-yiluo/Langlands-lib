# Local tests on the generated family in standard degree $N$

`WeakGlobalization.WeakFamilyStatement` is a conditional reduction of Arthur's
Assumption 5.4.1 and Mok's Assumption 6.4.1 for the nonarchimedean argument.
It uses [`Setting`](../Real/RestrictedTrace.md), with `seed` the sum with
its original multiplicities. `Generator P` indexes the *distinct* blocks in
its support. `P.InFamily p` allows every multiplicity, zero included, with
total degree $N$. Retain every lift to an elliptic datum, even when several
lifts have the same standard sum. The statement does not require
`Setting.Membership`. That condition imposes square-integrability and a
product decomposition on the chosen lift, inappropriate here.

## Inputs

`Spectrum.pieces` decomposes a standard local block into a multiset of
irreducibles. At a real place use the trivial and sign lines and the
self-dual two-dimensional Weil representations indexed by positive weight.
At a complex place use the angular characters indexed by integer weight.
Use the actual local decomposition, with embedding twists included. The
model records the following consequences needed in degree $N$.

* Each generator is self-dual in the appropriate sense and has degree
  strictly less than $N$. Each auxiliary decomposition has no repetitions.
  For Arthur each generator of higher rank has a plane that occurs in no
  other generator at that place. Each rank-one generator has orthogonal
  sign and a place where its sign line occurs in no other generator.
  These follow from relative general position and the choices in (6.3.6).
  One may also use further places with different line patterns. For Mok
  every generator has an angular character peculiar to it at every place.
  The extension is totally complex. The finite set $V$ is nonempty.
* `ImageRules` records the type computations. For an elliptic standard
  sum with a single parity the dual shape in Arthur is determined by that
  parity. In Mok the localized datum is simple of that parity. Here a
  simple datum over a real place nonsplit in the CM extension is indexed
  by the parity of its standard image, with equivalence of data as in Mok.
  A product with two nonempty factors of opposite parity cannot have such
  a multiplicity-free homogeneous sum. In a simple local image a summand
  of opposite parity needs a nondegenerate alternating multiplicity space
  and therefore even multiplicity. This condition is required throughout
  the enlarged fibre, including its unbounded parameters. `count` first
  localizes the whole standard sum and expands each block, so coincident
  local constituents from different parents count together.
* For each family lift with finite centre of the normalized centralizer,
  `Coordinates` splits each multiplicity between the two possible target
  types. Use zero in a missing factor. Opposite-type multiplicity is even.
  For each multiplicity $m\ge2$ in one factor, `Axis` requires an injective
  parameterization by $\mathbb C^\times$ of a torus direction and the action
  there of the Borel lift. For a symplectic multiplicity space or odd
  orthogonal space the component acts trivially on this direction. On an
  even orthogonal space the diagram automorphism inverts the last
  coordinate and fixes the earlier ones. Thus the first coordinate changes
  only for $O(2)$ with nontrivial determinant. Use the normalized torus,
  allowing reparameterization after a finite central quotient. Only in
  this $O(2)$ case is a nontrivial detector needed. For an isolated local
  constituent the diagonal inclusion of the multiplicity factor preserves
  its determinant, and the local determinant factors through the local
  R-group. `read` states that coordinate equality for every component.
  The common scalar on a double block has determinant one. All these
  descriptions of the actual fibres, centralizers, torus and projection
  maps must be verified when applying the reduction. In particular the
  torus axis must survive normalization. The statement makes no inference
  from an unnormalized torus in a low-rank torus datum.

## Conclusion and reasoning

`Spectrum.Tests` extends `Setting.ArchTests` directly. The following is
the mathematical route to the statement.

1. Test (a) has no degree-$N$ singleton because of the strict bound. At
   the smaller generator degrees the discrete real images have to come
   from the simple globalizations themselves.
2. For (b) choose any auxiliary place unless an Arthur line of rank one
   occurs, in which case use its marked place. A constituent isolated in
   its generator has multiplicity one in the expanded sum when the
   generator occurs. Hence a simple competitor would force its own parity
   on every higher-rank generator and on the marked line. All the other
   rank-one generators have the same orthogonal parity. Apply the global
   type computation. For Mok every generator is detected at every place.
3. For (c) a repeated block must be repeated in at least one factor by
   the evenness rule. A regular element cannot fix the corresponding
   infinite axis pointwise. It must therefore act by reflection in a good
   double block. Take an isolated constituent of that generator. Its local
   R-coordinate is nontrivial, ruling out the kernel in (c). In particular
   a symplectic double or an orthogonal triple never gives a regular
   element by this calculation. For Mok any place works.

This file states the reduction. It does not construct cuspidal classes,
prove the structural inputs, or use a trace identity or a local
intertwining relation.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 172–174 (4.2.2–3), p. 285 Assumption 5.4.1, pp. 320–327
  Proposition 6.3.1 and proof, pp. 329–331 (6.3.12) and its application.
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  p. 178 Assumption 6.4.1, pp. 197–201 Proposition 7.3.1 and Remark 7.3.2,
  pp. 202–203 (7.4.4) and Proposition 7.4.1.
