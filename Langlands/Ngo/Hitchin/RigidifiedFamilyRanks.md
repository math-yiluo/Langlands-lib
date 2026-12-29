# Ranks of a rigidified family on the parameter scheme

`RigidifiedFamilyRanksStatement` specializes `PicardFamilyRanksStatement` to a representation of rigidified classes with the contracted product law. The curve \(X/k\), coefficient scheme \(C/X\), and smooth affine commutative group \(J/C\) are fixed. The parameter over \(U\) is restricted along \(p:S\to U\), with a marking \(x:S\to X\). For a test \(z:Z\to S\), `restrictedMark` gives the same marking over the composite parameter, with underlying map \(x\circ z\).

Assume the presenting group is smooth of relative dimension \(d\). Let \(\Delta\) be invariant under extensions of algebraically closed fields. On each geometric fibre suppose that the unframed Picard group has affine rank \(m=\Delta(pz)\), that sections of the centralizer embed naturally in a finite étale group, and that the group at the mark is smooth of relative dimension \(r\).

The geometric fibre represents the framed classes over the composite parameter and admits a `HasFramingProjection` comparison with every unframed model. Its Chevalley ranks are precisely \((a,r+m)\) for an \(a\) satisfying \(a+m+r=d\). The affine dimension at any point is \(r\) plus the descended value of \(\Delta\). On any pullback, the stratum of affine dimension \(r+n\) equals the inverse image of the level \(\Delta=n\) as a set.

The comparison uses the geometry of the framing projection and change of parameter on the fixed curve. The existence of a family representation and the unframed geometric rank computation are hypotheses.
