# Geometric points of a connected reductive group as central times cover points

Let \(H\) be a connected reductive group over a field \(k\), \(d:D\to H\) its derived subgroup
and \(\pi:C\to D\) the simply connected cover (`IsSimplyConnectedDerivedCover d π`), and let
\(K\) be an algebraically closed extension of \(k\).

## Lifting points along surjections

`exists_affinePoint_lift_of_surjective`: a \(K\)-point of \(Y\) lifts along a surjective morphism
\(f:X\to Y\) of schemes over \(k\) that is locally of finite type. This is
`Langlands.exists_point_lift_of_locallyOfFiniteType_surjective` on the underlying schemes; the
lift lies over \(\operatorname{Spec}k\) because the point of \(Y\) does.

## The decomposition

`exists_central_mul_coverPoint`: every \(x\in H(K)\) is a product \(x=z\,d(\pi(c))\) with
\(c\in C(K)\) and \(z\in H(K)\) commuting with every point of \(H(K)\) and lying in
\(t(T(K))\) for every maximal torus \(t:T\to H\).

*Proof.* `reductiveCentralTorusSurjectivity` gives a central torus \(i:Z\to H\) such that the
product map \(Z\times D\to H\) (`subgroupProductMap i d`) is surjective; it is locally of finite
type since \(Z\) and the smooth group \(D\) are. Lift \(x\) to \((z',w)\in Z(K)\times D(K)\),
then lift \(w\) along the central isogeny \(\pi\) (surjective and locally of finite
presentation) to \(c\in C(K)\). The point \(z=i(z')\) is central (centrality of \(i\)), hence
lies in the centralizer of every maximal torus, which is the torus itself
(`center_le_torusCentralizer` and `maximalTorusCentralizer`).
