# Ambient Killing pairings on locally matched subgroups

`Langlands.GroupScheme.LocalGroupIso.killing_of_match` compares two maps $i:Z\to G$ and $j:Z\to H$ over $K$. The groups are affine, and the two ambient groups are locally of finite type. Suppose a local isomorphism $\varphi$ over a field extension $L/K$ carries $i$ to $j$ on every relative test. Then $di$ and $dj$ pull the two ambient Killing pairings back to the same form. This lemma allows a degenerate restriction, as needed for `InnerCentralizerCenterStatement`.

The proof first converts the equation on points to an equation of base-changed homomorphisms. In `toBaseChangeIso_comp_of_match` test on points over the cover, project to ambient points with `baseChangePointsEquiv`, and apply the given matching equation at the canonical cover point of each test. Projection is injective, so the homomorphisms agree.

`killing_kernelFieldExtension` uses the Lie equivalence from the scalar extension of the tangent Lie algebra to the tangent algebra of the base change. It is the composite of `Lie.kernelScalarExtensionLieEquiv` and the inverse of `Lie.kernelBaseChangeLieEquiv`. It sends $1\otimes v$ to the actual extended tangent vector. Invariance of the Killing form under this equivalence and scalar extension of the trace give the old pairing mapped to $L$.

Finally, `Lie.kernelFieldExtension_target` and functoriality of the tangent map show that the Lie equivalence of the base-changed ambient groups matches the two images of each extended tangent vector. Pair two such vectors, use invariance again, and cancel the injective field map $K\to L$.
