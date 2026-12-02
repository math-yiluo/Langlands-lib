# The generic Galois action on a finite direct image

The theorem `Langlands.Henniart.Laumon.torsionGenericModuleFiniteLowerStar` proves
`TorsionGenericModuleFiniteLowerStarStatement` from
`Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`.

Let `f : Y ⟶ X` be a finite morphism of integral schemes sending generic point to
generic point. Let `U ⊆ X` and `V = f⁻¹(U)` be nonempty, with `f|_U : V ⟶ U` étale.
Set `K = K(X)` and `L = K(Y)`, with `K → L` induced by `f`. Choose an isomorphism
`τ : L^sep ≃ K^sep` compatible with the embeddings of `K`. For any commutative
coefficient ring `Λ` and étale sheaf `G` of `Λ`-modules on `V`, the geometric generic
stalk of `(f|_U)_* G` is isomorphic, as an abelian group with `Gal(K^sep/K)` action, to
the coinduction of the geometric generic stalk of `G` along
`j = galoisTransportHom τ hτ`. This homomorphism sends an automorphism `σ` of `L^sep`
over `L` to `τ σ τ⁻¹`.

## Proof

1. The generic fibre of `f` is `Spec L` over `Spec K`. The cartesian generic fibre
   square and the preimage square for `U` give the corresponding cartesian square
   for `f|_U` (`isPullback_curveGenericPoint_morphismRestrict`). Finite base change
   (`Etale.isIso_baseChangeMap_of_isFinite`) then identifies the generic pullback
   of the direct image with a direct image along `Spec L → Spec K`.
2. The two étale field equivalences `Scheme.etaleSheafEquivDiscreteModule` use the
   geometric points defined by the respective separable closures. On an étale germ
   over `Spec K` at a point `x`, the comparison for pullback sends the germ to the
   pullback of its section at the lift of `x` over `Spec L`. The lift is formed using
   precomposition by the scheme isomorphism from `τ` and the pullback square of the
   étale object. Comparing both projections shows that the lift of `(j σ) · x`
   is `σ` applied to the lift of `x`. The germ formula and this equivariance give
   `fieldPullbackResIso`, identifying pullback with restriction along `j`.
3. The range of `j` is open and of finite index. It is also closed, hence compact
   in the profinite Galois group. The continuous inverse from the range to
   `Gal(L^sep/L)` is a homeomorphism by compactness and the Hausdorff property, so
   `j` is continuous and open. For an equivariant function `b` in `coinducedAction`,
   take one representative `c` of each right coset of the range. The intersection
   of the open subgroups `c⁻¹ j(Stab(b(c))) c` fixes `b` under right translation on
   every coset. Thus `coinducedAction` is discrete. Evaluation at `1` and the map
   sending `ψ : Res M → N` to `m ↦ (g ↦ ψ(g · m))` give inverse natural maps on
   morphisms, proving `resDiscreteCoinducedAdjunction`.
4. By uniqueness of right adjoints, the pullback comparison identifies the étale
   direct image over the fields with coinduction (`fieldLowerStarCoinducedIso`).
   Direct image commutes with forgetting to abelian sheaves by definition.
   The isomorphism `Etale.upperStarForget₂Comparison` exchanges forgetting
   coefficients and pulling back to each generic point. Composing these
   comparisons with finite base change gives the asserted isomorphism.

## Source

Raynaud uses induction in the local-term calculation for a finite direct image in
§4, Lemme 1. In the finite Galois case with a constant sheaf on the cover, Lemme 2
describes the generic action on functions on the finite Galois group by right
translation. The proof here derives the corresponding coinduction formula for
arbitrary étale module sheaves in the statement from the étale field equivalences
and the direct-image adjunction. [M. Raynaud, *Caractéristique d'Euler-Poincaré
d'un faisceau et cohomologie des variétés abéliennes*, Séminaire Bourbaki 286
(1965), §4, printed pp. 133–134](https://www.numdam.org/item/SB_1964-1966__9__129_0/).
