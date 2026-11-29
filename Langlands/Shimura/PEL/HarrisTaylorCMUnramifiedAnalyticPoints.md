# Semilinear points of the unramified CM analytic tower

At a finite place of the CM base, the Krull group of the maximal unramified algebraic extension acts on the completed coefficient field by the isometric extensions of its actual field automorphisms. Evaluation is jointly continuous. The arithmetic Frobenius is the completed lift of the residue-cardinality power automorphism.

On each represented unramified scheme level, the semilinear map on the second factor of the scheme pullback induces a continuous map on the underlying analytic points. The semilinear analytification formula evaluates sections on the same affine opens by the actual pullback of sections. These are the point spaces of the localized analytification of the unramified tower.

The unramified field and level spaces are those of Harris, *Galois properties of cohomological automorphic forms on GL(n)*, (4.3) (1999), with completion for analytic use. The analytic semilinearity convention is that of Berkovich, *Étale equivariant sheaves on \(p\)-adic analytic spaces*, §1.1.1(i) (1996).

The point maps commute with every transporter by naturality of the scheme action. Inverse scalar maps induce inverse point maps, and the unramified Galois group acts through the opposite automorphism group of the point tower, following the order of spectrum maps. The arithmetic Frobenius gives a specific natural isomorphism of this tower.

`cmUnramifiedAnalyticPointEvaluation` gives joint continuity at each level for the Krull topology on the Galois group and the analytic topology on the points. This is the evaluation of the same tower automorphisms, as proved by `cmUnramifiedAnalyticPointEvaluation_apply`. The construction uses scalar orbit continuity and the jointly continuous point evaluation on the scheme base change.
