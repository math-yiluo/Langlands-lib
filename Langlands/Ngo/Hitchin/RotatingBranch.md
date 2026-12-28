# Rotation at a tame point of a finite flat cover

`Langlands.Ngo.Hitchin.RotatingBranchStatement` assumes `DiscBranchStatement`.
Let `p : Z ⟶ X` be a finite flat morphism of smooth curves of relative
dimension one over an algebraically closed field `k`, with `X` proper and
geometrically connected. Suppose a finite group acts on `Z` over `X`.
On a nonempty open `U` the map is étale and for any two geometric points
over the same point of `U` with the same field of definition and base map
there is exactly one group element carrying the first to the second.

Take a coordinate disc `d` at an exceptional support point and a closed
point `y` above its centre. Suppose the order of the stabilizer `I` of `y`
is nonzero in `k`. Then `d.HasRotatingBranch p y τ` holds for this action.
In particular a clopen integral branch through `y` has tame coordinates
and a generating rotation over the Laurent series field. The rotation on
the integral closure induces the inverse of a generator of `I` on the map
to `Z`, and the generator has order the branch field degree.

This is the local geometric input to the tame sheet comparison for Ngô's
component calculation in Proposition 4.10.3 (published edition, pp. 72–73)
and §5.5. The condition on the order only concerns the point stabilizer.
