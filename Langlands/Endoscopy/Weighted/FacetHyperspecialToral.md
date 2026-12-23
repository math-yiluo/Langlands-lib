# Integral toral vectors of a test chart lie in the geometric lattice

Module `Langlands.Endoscopy.Weighted.FacetHyperspecialToral`.

Let `C` be a local Levi datum over the nonarchimedean local field `F`, `a` a test pinning of `C`
and `e` an expansion of the test chart of `a` along a word `w`. Write `K` for the separable
closure of `F` and `ν` for the additive valuation `LocalField.algebraicExtensionAddValuation F K`.
A toral point `X : ToralPoint D K` assigns a coordinate in `K` to every character of the split
maximal torus of the pinning, and `e.chart.expand (X, 0)` is the corresponding toral vector of
the Lie algebra of `C.G` over `K`. The module proves that toral vectors with integral
coordinates lie in the geometric lattice `C.geometricLattice`. Together with the forward
direction `TestPinning.toral_nonneg_of_mem` (module
`Langlands.Endoscopy.Weighted.FacetHyperspecialLattice`) this describes the toral part of the
geometric lattice in chart coordinates.

## General lemmas on split tori

- `splitTorus.lieKernelMapLinear_infinitesimalLinear`: for an `R`-algebra map `f : A → B`, the
  map of Lie algebras of the split torus `splitTorus (Spec R) I` induced by `f` sends the tangent
  vector with coordinates `v : I → A` to the tangent vector with coordinates `f ∘ v`. Proof: both
  sides are compared through the unit coordinates `splitTorus.algebraPointsEquiv` over the dual
  numbers of `B`, using their naturality `algebraPointsEquiv_naturality`; the infinitesimal unit
  `1 + v_j ε` is sent to `1 + f(v_j) ε`.
- `splitTorus.algebraPointsEquiv_affineBaseChangeEquiv`: for a `k`-algebra `K` and a
  `K`-algebra `B`, a `B`-point of the split torus over `K`, carried to the base change of the
  split torus over `k` (by `splitTorus.baseChangeIso`) and then to a `B`-point of the split torus
  over `k` (by `Lie.affineBaseChangeEquiv`), has the same unit coordinates. Proof: by
  `affinePointsEquiv_baseChangeIso_inv` and
  `IntegralModel.SplitTorusClosure.affinePointsEquiv_eq_of_left_eq`, since the two points have
  the same underlying morphism to the torus (`Lie.affineBaseChangeEquiv_left`).
- `IntegralModel.splitTorusModel_lieMap_infinitesimalLinear`: for a domain `R` with fraction
  field `K`, the Lie map of the split torus model `IntegralModel.splitTorusModel R K I` sends the
  tangent vector with coordinates `v : I → R` to the generic tangent vector with coordinates
  `algebraMap R K ∘ v`. Proof: unfolding the Lie map, the first lemma moves the coordinates from
  `R` to `K`; the second lemma identifies the result after the base change isomorphism of the
  split torus, compared again through unit coordinates over the dual numbers of `K`.
- `IntegralModel.splitTorusModelHom`: a morphism `j` from the split torus over `R` to the group
  of an integral model `N` is a morphism of integral models from the split torus model to `N`
  over its generic fibre `N.genericSplitTorusHom j`.

## `TestPinning.toral_mem_of_nonneg`

Hypotheses: a domain `O` with fraction field `K` whose image in `K` is exactly the set of
elements of nonnegative valuation (`hO`), compatible `𝒪[F]`-algebra structures, a split torus
`i : splitTorus (Spec O) I ⟶ (C.B.baseChange O K).group` of the base change of the model `C.B`
to `O`, and an isomorphism `φ` of the generic split torus over `K` with the split maximal torus
of `a.p` such that the generic fibre of `i` is `φ` followed by the inclusion of that torus
(`hi`). Conclusion: if `0 ≤ ν (X χ)` for every character `χ`, then
`e.chart.expand (X, 0) ∈ C.geometricLattice`.

Proof as implemented.

1. The chart's toral description `e.chart.toral X` gives a tangent vector `ξ` of the split maximal
   torus of `a.p` whose character values are the coordinates of `X`, and
   `e.chart.expand (X, 0)` is the image `kbc (toralVector ξ)` of the toral vector of `ξ` under
   the identification `kbc = Lie.kernelBaseChangeLinearEquiv` of the Lie algebra of the base
   change with the geometric Lie kernel of `C.G` (the adjoint action of `1` is the identity).
2. Transport `ξ` along `φ⁻¹` to a tangent vector `ζ` of the generic split torus and write
   `ζ = infinitesimalLinear v` with coordinates `v : I → K`.
3. Each coordinate `v j` is the dual-number part of the value at `ζ` of the `j`-th coordinate
   character of the split torus (the preimage of `Pi.single j 1` under
   `splitTorus.characterLatticeEquiv`) (`splitTorus.characterValue_infinitesimalPoint`). By
   `Lie.characterValue_comp` this equals the value at `ξ` of the corresponding character `ψ` of
   the pinning's torus, which is the coordinate `X χ'` for a character `χ'` with
   `e.chart.L.weight χ' = ψ` (the weight map is surjective). Hence `0 ≤ ν (v j)`.
4. By `hO` choose `vO : I → O` with `algebraMap O K ∘ vO = v`, and let `tO` be the tangent
   vector of the split torus over `O` with coordinates `vO`. Naturality of Lie maps for the model
   morphism `IntegralModel.splitTorusModelHom (C.B.baseChange O K) i` and
   `splitTorusModel_lieMap_infinitesimalLinear` show that the Lie map of the base changed model
   sends `i_* tO` to the generic vector `Lie.targetMapLinear (genericSplitTorusHom i) ζ`. By `hi`
   this generic vector is `toralVector ξ`, because `φ⁻¹` followed by `φ` and the inclusion is the
   inclusion.
5. So `toralVector ξ`, viewed in the generic Lie algebra of `C.B.baseChange O K`, lies in its Lie
   lattice. By `LocalModel.mem_geometricLattice_iff_baseChange` (module
   `Langlands.Endoscopy.Weighted.GeometricLatticeBaseChange`) for the smooth model `C.B`, this is
   membership of `kbc (toralVector ξ) = e.chart.expand (X, 0)` in the geometric lattice.

## `TestPinning.toral_mem_iff`

Under the same hypotheses, `e.chart.expand (X, 0) ∈ C.geometricLattice ↔ ∀ χ, 0 ≤ ν (X χ)`: the
forward direction is `TestPinning.toral_nonneg_of_mem`, the reverse direction is
`TestPinning.toral_mem_of_nonneg`.

## `TestPinning.toral_mem_of_integral`

If `C` is integral (`hC : C.Integral`), then for every toral point `X` with `0 ≤ ν (X χ)` for
all `χ`, the vector `e.chart.expand (X, 0)` lies in `C.geometricLattice`. Proof:
`exists_integralSplitTorus C hC a` (module `Langlands.Endoscopy.Weighted.FacetHyperspecialSplit`)
gives a split torus of the base change of `C.B` to the valuation ring
`extensionIntegers F K` of `K` with the generic fibre required by `hi`, and `integers_iff`
describes that valuation ring as the elements of nonnegative valuation; then apply
`TestPinning.toral_mem_of_nonneg`.
