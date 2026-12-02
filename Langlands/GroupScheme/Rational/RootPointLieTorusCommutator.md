# The torus commutator characterization of root-point Lie vectors

Let \(i:S\to G\) be a homomorphism from a commutative group scheme over a field \(k\),
and let \(a\) be a character of \(S\). Write \(k[\epsilon]\) for the dual numbers. The predicate
`RelativeRoot.IsTorusCommutatorTangent i a N v X` says that on each \(k\)-algebra \(A\)
with a map \(f:k[\epsilon]\to A\) and a point \(t\in S(A)\) satisfying
\(a(t)=f(1+\epsilon)\), the point \(f_*X\) satisfies
\[
  (f_*X)^{-1} i(t)v_A i(t)^{-1}v_A^{-1} \in N(A).
\]
Here \(X\) is a tangent at the identity, \(v\in G(k)\), and \(N\) is any subgroup
functor of \(G\). The definition uses the actual affine test points and their coefficient maps.

The characterization is derived from the weight-vector group comparison in
[`VectorPointLieEquiv`](VectorPointLieEquiv.md) and its two root applications in
[`RootPointLieEquiv`](RootPointLieEquiv.md) and
[`RootQuotientLieEquiv`](RootQuotientLieEquiv.md).

## Computation

The root comparisons use a split torus \(S\), a nonzero \(a\), and a smooth affine
ambient group \(G\).

- `vectorPointLieEquiv_affineMap_eq_action_mul_inv` works on a vector group with natural
  coordinates of weight \(a\). Conjugation is replaced by the given torus action, so
  the coordinate of the commutator at an original coordinate \(z\) is
  \(a(t)z-z=f(\epsilon z)\). Coordinate injectivity gives equality of the test points.
- `rootPointLieEquiv_isTorusCommutatorTangent` uses the representing root group when
  \(a\) has no higher multiples that are roots. The representing map intertwines the
  torus action with conjugation in \(G\). Applying it to the vector identity proves the
  predicate with \(N=\bot\).
- `DoubleRootCommutatorPairing.rootQuotientPointLieEquiv_isTorusCommutatorTangent`
  takes represented root groups \(U_a\) and \(U_{2a}\) and a supplied
  `DoubleRootCommutatorPairing` with \(U_a\) and the vector quotient affine.
  Assume no \(na\) with \(n\ge 3\) is a root. Given \(p\in U_a(k)\), apply the
  quotient point-to-Lie map to the image of \(p\). Lift the resulting weight-\(a\)
  tangent to a tangent of \(U_a\) using `representedTangentLinearEquiv`. The
  differential of this lift along the quotient map agrees with the vector-group
  comparison by
  `rootQuotientLieMap_eq_of_sub_mem`. The commutator discrepancy therefore maps to the
  identity in the quotient and belongs to the subgroup \(U_{2a}\).

## Uniqueness

For a split torus \(S\) and a nonzero character \(a\), choose a cocharacter
\(\nu\) with positive pairing \(D=\langle a,\nu\rangle\) by
`IsSplitTorus.exists_pairing_eq_pos`. The algebra
\[
  k[\epsilon][T]/(T^D-(1+\epsilon))
\]
is finite free of positive rank over \(k[\epsilon]\). Its adjoined root \(T\) is a unit.
The point \(\nu(T)\) evaluates under \(a\) to \(1+\epsilon\) in this algebra, by
`Lie.characterValue_cocharacter`. This constructs a test even when the characteristic
divides \(D\).

For affine \(G\), `IsTorusCommutatorTangent.sub_mem` cancels the shared commutator
after this base extension. If \(N\) has fpqc-local membership, the difference of
the two tangents then lies in `tangentSubmodule N` over \(k\).
In the same affine setting, `IsTorusCommutatorTangent.eq_of_bot` uses the trivial
subgroup, whose tangent is zero.

`IsTorusCommutatorTangent.eq_of_double` additionally assumes \(G\) smooth and
takes both tangents in the weight space of \(a\). It uses representability of
\(U_{2a}\) for fpqc locality. When \(2a\) has no higher multiples that are roots,
its tangent lies in weight \(2a\). The two weight-\(a\) vectors therefore coincide
by disjointness of the weight spaces.
