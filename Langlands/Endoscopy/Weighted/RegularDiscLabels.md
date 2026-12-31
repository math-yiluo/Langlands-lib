# Picard labels for full-level cosets on a regular disc

Let a smooth affine group scheme `G` act on `V` over `X`, and let
`χ : V ⟶ C` be an affine `G`-invariant morphism. Assume the stabilizer
evaluation for a commutative affine, flat, locally finitely presented group
scheme `J` over `C` gives a gerbe presentation on the open `O` in `V`.
The affineness of `χ` ensures that the field space on the disc is separated.

For a parameter `a` and disc `u` in the family, suppose the entire arc
`u ≫ a.left` takes values in an open `rs` whose inverse image under `χ` lies
in `O`. Fix a reference section `r` of the field space on the disc. For an
algebraically closed field `K` over the coefficient ring, let `B₁` be a loop
chart that identifies the chosen subgroup with positive loops and the coset
test with integrality for `fixedDatum r O`.

`DiscLoop.awayEquiv` identifies the passing cosets with the points of the
affine Grassmannian of the pulled-back regular centralizer. It first uses
`IntegralLoopChart.springerEquiv` to obtain a Springer point. The inverse of
`DiscLoop.fixedOrbit` then gives the unique Picard class moving the reference
point to that Springer point. This is the local comparison used away from the
marked discs in the geometric product formula.

By `awayEquiv_unit` the Picard label is the identity exactly at the identity
coset. Indeed, the orbit map sends the identity to the reference point, and
the loop chart detects that point by the coset of one. For a translation `t`
whose image in loops equals the reference evaluation of a centralizer loop
`j`, `awayEquiv_translate` gives multiplication by the class of `j` whenever
the input and output pass the test. Applying the orbit map reduces this to
`fixedOrbit_mul` and `springerEquiv_translate`.
