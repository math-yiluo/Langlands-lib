# Transport of apartment points through scalar extension

Let \(K/k\) be a field extension, \(v\) and \(w\) integer-valued
valuations of \(k\) and \(K\), and \(H\) an affine group over \(k\) whose
base change \(H_K\) is connected reductive. For building data \(B\) of
\(H\) over \((k,v)\) (`IntegerValuationBuildingData`: a maximal split
torus \(i\colon S\to H\), an apartment class, a centralizer datum and
their compatibility) write \(S_K\to H_K\) for the base change of \(i\).
The module shows that an automorphism relation between points of two
apartments over \(k\) passes to the corresponding points over \(K\),
whenever the upstairs points restrict literally to rescaled lower points.

## Definitions

- `IntegerValuationBuildingData.AutomorphismMapsPoint B B' f x x'`: for
  an automorphism \(f\) of \(H\) and points \(x\), \(x'\) of the apartments
  of \(B\), \(B'\), there are \(g\in H(k)\) and an isomorphism
  \(e\colon S\cong S'\) of the tori with
  \((\operatorname{Int}(g)\circ f)\circ i=i'\circ e\) (both sides map
  \(S\) to \(H\)), such that the
  comparison of reduced buildings (`buildingComparison`) along
  \((e,\operatorname{Int}(g)\circ f)\) sends the class of \(x\) to
  \(g\) times the class of \(x'\). The theorem
  `MaximalUnramified.BuildingData.automorphismMapsPoint_iff` shows that
  over the maximal unramified extension of a local field this is the
  relation `MaximalUnramified.BuildingData.AutomorphismMapsPoint`.
- `IntegerValuationBuildingData.baseChangeData B hH hi A C hA`: building
  data for \(H_K\) over \((K,w)\) whose torus and inclusion are literally
  the base changes \(S_K\to H_K\) of those of \(B\), with the supplied
  maximality proof `hi`, apartment class \(A\), centralizer datum \(C\)
  and compatibility `hA`.

## Main statement

`RamifiedAutomorphismPointTransportStatement` (universe parameter `u`,
proved by `ramifiedAutomorphismPointTransport`) assumes building data
\(B\), \(B'\) for \(H\) whose base-changed tori are maximal split in
\(H_K\), and building data \(B_K\), \(B'_K\) of the form `baseChangeData`
on these tori. It also assumes maps \(E\), \(E'\) from the apartments of
\(B\), \(B'\) to those of \(B_K\), \(B'_K\), a real \(c\), and a map
\(\Phi'\) from the reduced building of \(B'\) to that of \(B'_K\), with:

1. the literal restriction (`RootFunctionFamily.fieldRestrict`, the value
   at a character \(a\) and \(g\in H(k)\) is the value at \(a_K\) and
   \(g_K\)) of \(E(x)\) is the root-function family of \(x\) rescaled
   by \(c\) (`RootFunctionFamily.rescale`): the values lie in
   \(\mathbb{R}\cup\{+\infty\}\), every finite value is multiplied by
   \(c\) and every value \(+\infty\) is kept (also when \(c=0\)); the
   same holds for \(E'\);
2. literal restriction is injective on the apartment of \(B'_K\);
3. \(\Phi'\) sends the class of \(z\) to the class of \(E'(z)\);
4. \(\Phi'(g\cdot z)=g_K\cdot\Phi'(z)\) for \(g\in H(k)\).

It concludes: if \(\theta\) maps \(x\) to \(x'\)
(`AutomorphismMapsPoint B B' θ x x'`), then the base change \(\theta_K\)
maps \(E(x)\) to \(E'(x')\) for \(B_K\), \(B'_K\).

The theorem
`IntegerValuationBuildingData.automorphismMapsPoint_baseChangeData` is
the same result with the hypotheses as arguments.

## Proof

Take \(g\) and \(e\) from the relation for \(\theta\) and set
\(\theta_0=\operatorname{Int}(g)\circ\theta\). Base change of an inner
automorphism is the inner automorphism of the image point
(`baseChange_innerIso_hom`, `rationalExtend_eq_baseChangeBasePoint`), so
the base change of \(\theta_0\) is
\(\theta_1=\operatorname{Int}(g_K)\circ\theta_K\), and the base change
\(e_K\) of \(e\) satisfies the torus condition for \(\theta_1\). Use
\(g_K\) and \(e_K\) as the witnesses upstairs.

Let \(y\) be the image of \(x\) under the lower apartment comparison
along \((e,\theta_0)\). Transport of root-function families commutes with
literal restriction
(`RootFunctionFamily.fieldRestrict_transportEquiv`), and the restrictions
of \(E(x)\) and \(E'(y)\) are the rescaled \(x\) and \(y\). Hence the
upper apartment comparison sends \(E(x)\) to a point with the same
restriction as \(E'(y)\), and injectivity (hypothesis 2) makes the two
points equal. The lower relation says that the class of \(y\) is
\(g\) times the class of \(x'\). Applying \(\Phi'\) and hypotheses 3
and 4 shows that the upper building comparison sends the class of
\(E(x)\) to \(g_K\) times the class of \(E'(x')\).

## Source

The reduced building is the quotient (7.6.2) of \(G(k)\times A\) in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Remark
7.6.5, printed p. 266 (PDF p. 297); the building comparisons of the
Library realize the action of automorphisms on that quotient. The
comparison of buildings over a tame extension with the base field is
Theorem 12.9.2, printed p. 464 (PDF p. 495), where the lower building is
the Galois-fixed part of the upper one. The transport statement above,
for an arbitrary extension and arbitrary scaling \(c\), is derived from
these constructions and is not stated in the book. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
