# Proof of the rigidity of split coordinates

The module `Langlands.Endoscopy.Weighted.FacetSplitRigidityProof` proves
`Facet.SplitRigidityStatement` (module
`Langlands.Endoscopy.Weighted.FacetGeometricPieces`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.splitRigidity`.

## Statement

Let `S : SplitChart R k` be split coordinates over a field `k`, let `k̄` be
`AlgebraicClosure k`, and let `α` be an automorphism of the base change of `S.G`
to `k̄`. Suppose that

- `S.autPoints α (S.point h) = S.point h` for every `k̄`-point `h` of the pinned
  torus `S.p.toSplitPinning.torus`, and
- `S.autLie α (S.expand z) = S.expand z` for all coordinates `z : Residues R k`.

Then `α = 1`.

## Proof

Write `p = S.p.toSplitPinning`, the split pinning of the base change of `S.G`.
The proof checks the two hypotheses of the rigidity of pinned automorphisms,
`Langlands.GroupScheme.pinnedAutomorphismRigidity` (module
`Langlands.GroupScheme.Reductive.PinnedRigidityProof`): an automorphism `σ` of a
group with a split pinning over a field, with `p.inclusion ≫ σ.hom = p.inclusion`
and whose differential fixes every simple-root vector `p.pinning.rootVector a`, is
the identity.

1. *The automorphism is the identity on the torus.* The split torus `p.torus` is
   smooth over `k̄` (`IsSplitTorus.smooth`), hence reduced
   (`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`).
   Morphisms from a reduced scheme locally of finite type over an algebraically
   closed field into a separated scheme are determined by their rational points
   (`Langlands.GroupScheme.hom_ext_rationalPoints`); the target, the base change of
   `S.G`, is affine. A rational point `z` of the torus is the affine point `e ≫ z`
   with coefficients in `k̄`, where `e` is the identity of `Spec k̄` viewed as a map
   from the affine test scheme of the algebra `k̄`. Unfolding `SplitChart.point` and
   `SplitChart.autPoints`, the first hypothesis at `e ≫ z` says that the images of
   `(e ≫ z) ≫ p.inclusion ≫ α` and `(e ≫ z) ≫ p.inclusion` under the bijection
   `Lie.affineBaseChangeEquiv` agree. Hence `z ≫ p.inclusion ≫ α = z ≫ p.inclusion`
   for every rational point `z`, so `p.inclusion ≫ α.asIso.hom = p.inclusion`
   (`Grp.hom_ext`).
2. *The differential of the automorphism is the identity.* By definition
   `S.autLie α = κ ∘ dα ∘ κ⁻¹`, where `κ = Lie.kernelBaseChangeLinearEquiv` identifies
   the Lie algebra of the base change of `S.G` with `lieKernel S.G k̄` and
   `dα = Lie.targetMapLinear α.asIso.hom k̄`. Since `S.expand` is a linear equivalence
   onto `lieKernel S.G k̄`, every vector `v` of the Lie algebra of the base change has
   the form `κ v = S.expand z`, with `z = S.expand.symm (κ v)`. The second hypothesis
   at this `z` gives `κ (dα v) = κ v`, so `dα v = v` because `κ` is injective. In
   particular `dα` fixes every simple-root vector `p.pinning.rootVector a`.
3. `pinnedAutomorphismRigidity` then gives `α.asIso = Iso.refl`, which is `α = 1`
   (`Aut.ext`).

## Remarks

Only the two hypotheses of `SplitRigidityStatement` and the fact that `S.expand` is
onto the Lie algebra are used; the root data `S.raw`, the Levi coordinates `S.L` and
the splitting of the Galois action play no role. The group-theoretic content (an
automorphism that is the identity on a maximal torus and on the simple-root vectors
is trivial, B. Conrad, *Reductive group schemes*, Proposition 6.1.13(2)) is the
Library theorem `pinnedAutomorphismRigidity`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.
