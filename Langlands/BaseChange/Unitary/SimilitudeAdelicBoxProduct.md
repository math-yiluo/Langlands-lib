# Adelic orbital integrals on boxes

`similitudeCentralizerBox` cuts out a subset of the twisted centralizer by requiring the archimedean component to lie in $A$, each finite component at $v\in R$ to lie in $B_v$, and each remaining component to lie in the specified open subgroup. The archimedean condition can couple the infinite places.

`SimilitudeAdelicBoxProduct` states an identity for an adelic twist compatible with the local twists and their joint archimedean counterpart. The twisted centralizer at the given point is commutative. Outside $R$ the point belongs to the levels, the twist preserves them in the forward direction, and the local twisted coset condition holds. The set $R$ contains the exceptional set of the tensor level.

For measurable box conditions, multiply the adelic orbital integral of the tensor by the real mass of the centralizer box, viewed in $\mathbb C$. The result equals the product of the analogous mass and orbital factors at infinity and at $v\in R$. The ambient measure is the specified adelic Haar measure, with right invariance assumed, and the quotient measure is compatible with the chosen centralizer Haar measure. The equality uses Lean's integral convention for arbitrary complex functions. It requires no division by the mass of a box.

This is a derived form of the split orbital product. The finite-set splitting separates the joint archimedean factor and the places of $R$ from the remaining subgroup. The two measure identities in `SimilitudeTensorLevel` give the ambient volumes for this splitting.
