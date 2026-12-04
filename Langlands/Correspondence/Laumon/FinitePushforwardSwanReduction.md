# Reduction of the Swan formula for a finite direct image

Module `Langlands.Correspondence.Laumon.FinitePushforwardSwanReduction`, namespace
`Langlands.Henniart.Laumon`. It proves that three statements imply
`FinitePushforwardSwanStatement` (module
`Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`). That statement is the
Swan clause of the conductor formula for a finite direct image. Let `f : Y → X` be a finite
morphism of smooth integral curves over a finite field `k` with separable extension of function
fields. Let `K` be a constructible `ℓ`-adic complex on `Y`, with `ℓ` invertible in `k`, and `x` a
closed point of `X`. Then

`deg x · s_x(f_! K) = Σ_{y ↦ x} deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))`,

where `s` is the signed sum `Σ_i (−1)^i sw(𝓗^i)` of Swan conductors (`localSwanTerm`), `r(K)` the
generic rank (`genericRank`), `δ_y` the different exponent (`curveDifferentExponent`) and `e_y`
the ramification index. This is the degree-weighted ℓ-adic version of the Swan comparison
in Raynaud's proof of Lemme 1 (Séminaire Bourbaki 286, 1965, §4, p. 134), which invokes the
local induction formula for torsion sheaves over an algebraically closed residue field
(§1, Proposition 1(c), p. 131). In the finite-field formula, subtracting the tame contribution
in Serre's conductor induction formula (*Local Fields*, VI §2, Proposition 4 and its corollary,
printed pp. 101–102) gives the correction `δ_y + 1 − e_y`. The local residue degree
`[κ(y) : κ(x)]`, multiplied by `deg x`, gives the weight `deg y`.

The proof combines the following statements.

- `LocalTermsStatement` (module `Langlands.Correspondence.Laumon.EulerPoincare`, Laumon 1987,
  (2.2.1)) gives finiteness of the sums defining the local terms. Every cohomology sheaf of a
  constructible complex is lisse on some nonempty open. Its Swan conductor at a point is
  `lissePointSwan` on any such open. At a closed point, a completion choice exists and
  `lissePointSwan` equals `completionSwan` for every choice.
- `FinitePushforwardGenericMonodromyStatement` (module
  `Langlands.Correspondence.Laumon.FinitePushforwardMonodromy`) applies to nonempty lisse opens
  `U ⊆ X` for `𝓗^i(f_! K)` and `V ⊆ Y` for `𝓗^i(K)`. It identifies the generic monodromy of
  `𝓗^i(f_! K)|_U` with the representation induced from the generic monodromy of `𝓗^i(K)|_V` along
  `galoisTransportHom τ hτ`, for every isomorphism `τ` of separable closures over `K(X)`.
- `InducedCompletionSwanStatement` (module
  `Langlands.Correspondence.Laumon.InducedCompletionSwan`) gives the comparison
  `deg x · sw_x(Ind A) = Σ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`.
  It applies to a continuous `ℓ`-adic representation `A` of `Gal(K(Y)^sep/K(Y))` defined over
  a finite extension of `ℚ_ℓ` and to arbitrary completion choices at the closed points.

## Main results

- `exists_separableClosure_ringEquiv` gives, for a separable extension `KY / KX`, a ring isomorphism
  `SeparableClosure KY ≃+* SeparableClosure KX` that is the identity on `KX`.
- `completionSwan_eq_ladicSwan_restrict` expresses `completionSwan U ℓ F D` as `ladicSwan`, along
  `D.φ⁻¹`, of the restriction of `genericMonodromy C U ℓ F` to the decomposition group
  `Gal(K(C)^sep / placeDecompositionField C W Q)`.
- `finrank_genericMonodromy_eq_finrank_genericStalk` equates the dimension of the generic
  monodromy of `H|_U`, lisse on a nonempty open `U`, with the dimension of the generic geometric
  stalk of `H`.
- `degreeOver_mul_sheafSwan_lowerShriek` gives the equality below for each degree `i` under the
  three input statements.
  `deg x · sw_x(𝓗^i(f_! K)) = Σ_{y ↦ x} deg y · (sw_y(𝓗^i K) + (δ_y + 1 − e_y) dim 𝓗^i(K)_η̄)`.
- `finitePushforwardSwan_of_inputs` combines the identities in each degree to give
  `FinitePushforwardSwanStatement`.

All are in the universe `u` of the curves. `InducedCompletionSwanStatement` is used at the
coefficient universe `u + 1` of the generic monodromies.

## Proof

**Transport of separable closures.** For a separable extension `KY / KX`,
`SeparableClosure KY` is also a separable closure of `KX`. The isomorphism
`IsSepClosure.equiv` over `KX` gives `exists_separableClosure_ringEquiv`.

**Completion Swan conductors** (`completionSwan_eq_ladicSwan_restrict`). By definition,
`completionSwan U ℓ F D` is `ladicSwan` of the boundary monodromy of `F` at `D`. The boundary
monodromy is equivalent to the restriction of the generic monodromy to the decomposition group
(`boundaryMonodromyRestrictionEquiv`). Equivalent representations have the same Swan conductor
(`ladicSwan_eq_of_equiv`).

**Dimensions** (`finrank_genericMonodromy_eq_finrank_genericStalk`). Let
`Ω = SeparableClosure K(C)`. The generic monodromy has the dimension of the geometric stalk of
`H|_U` at the geometric point `Spec (AlgebraicClosure Ω) → Spec Ω → Spec K(C) → U`, that is,
`fieldGeometricPoint K(C) Ω` followed by `curveGenericPoint C U` (`finrank_genericMonodromy`).
The field `AlgebraicClosure Ω` is in general larger than `Ω`, since `K(C)` need not be perfect.
The generic stalk of `H` is its geometric stalk at the generic geometric point
`Spec (AlgebraicClosure K(C)) → C` (`genericGeometricPoint`, `genericStalk_finrank_eq`). The
generic point of `C` lies in every nonempty open `U` (`genericPoint_spec`), and both geometric
points lie over it.
The unique point of `Spec K(C)` maps to the generic point
(`Scheme.fromSpecStalk_closedPoint`). A lisse sheaf has geometric stalks of the same dimension at
geometric points over the same point (`finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf`,
with `finrank_geometricStalkFunctor_comp` for the restriction to `U`).

**One cohomology sheaf** (`degreeOver_mul_sheafSwan_lowerShriek`). Write `L = f_! K`, fix `i`,
and choose `τ` by `exists_separableClosure_ringEquiv`.

1. By `LocalTermsStatement`, choose nonempty opens `U ⊆ X` and `V ⊆ Y` on which `𝓗^i(L)` and
   `𝓗^i(K)` are lisse.
2. `sw_x(𝓗^i L)` is `lissePointSwan` on `U`. It equals `completionSwan` for a completion choice
   `cx` at `x`, which exists by `LocalTermsStatement`. By `completionSwan_eq_ladicSwan_restrict`,
   it is the Swan conductor of the restriction of `genericMonodromy (𝓗^i(L)|_U)` to the
   decomposition group of `cx`.
3. `FinitePushforwardGenericMonodromyStatement` gives an equivalence of this generic monodromy
   with the representation induced from `A = genericMonodromy (𝓗^i(K)|_V)` along
   `galoisTransportHom τ hτ`. Restriction preserves the equivalence
   (`FiniteRepresentation.restrictEquiv`), and `ladicSwan_eq_of_equiv` replaces the restricted
   generic monodromy by the restricted induced representation.
4. `A` is continuous and defined over a finite extension of `ℚ_ℓ`. With `Ω` the separable
   closure of `K(Y)`, `fieldGaloisToAut_isHomeomorph` shows that `fieldGaloisToAut` is a
   homeomorphism from `Gal(Ω/K(Y))`, with its Krull topology, onto the automorphism group of the
   finite étale fibre functor at `fieldGeometricPoint K(Y) Ω`. Continuity of this map gives
   continuity of `A` (`isLadicContinuous_fieldMonodromyRepresentation`). The homeomorphism
   transfers compactness from that automorphism group to `Gal(Ω/K(Y))`, and a continuous
   representation of a compact group is defined over a finite extension of `ℚ_ℓ`
   (`isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation`). Choose a completion
   choice `cy y` at every closed point `y` of `Y` (by `LocalTermsStatement`).
   `InducedCompletionSwanStatement` with `cx` and `cy`
   rewrites the left side as `Σ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`.
5. In each summand, `sw_y(A)` with the choice `cy y` is `completionSwan` on `V`
   (`completionSwan_eq_ladicSwan_restrict`). This is `lissePointSwan` on `V`, which is
   `sw_y(𝓗^i K)` (both by `LocalTermsStatement`). Finally, `dim A` is the dimension of the
   generic stalk of `𝓗^i K` (`finrank_genericMonodromy_eq_finrank_genericStalk`).

**Assembly** (`finitePushforwardSwan_of_inputs`). By `LocalTermsStatement`, the functions
`i ↦ sw_x(𝓗^i L)`, `i ↦ dim 𝓗^i(K)_η̄` and `i ↦ sw_y(𝓗^i K)` have finite support. The last
condition is needed only for the finitely many `y` in `fibreFinset f x`. Let `T` be a finset of
degrees containing all these supports. Then `s_x(L)`, `r(K)` and each `s_y(K)` are sums over `T`
(`finsum_eq_sum_of_support_subset`), and the sum over the fibre is a finset sum over
`fibreFinset f x` (`finsum_finitePoints_fibre_eq_sum`). Multiplying `s_x(L)` by `deg x` and
applying `degreeOver_mul_sheafSwan_lowerShriek` in each degree gives
`Σ_{i ∈ T} (−1)^i Σ_{y} deg y · (sw_y(𝓗^i K) + (δ_y + 1 − e_y) dim 𝓗^i(K)_η̄)`. Exchanging the
two finite sums (`Finset.sum_comm`) and distributing gives the right side, term by term (`ring`).

## Sources

- G. Laumon defines the local terms `s_x` and `r(K)` in *Transformation de Fourier, constantes
  d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.2.1),
  pp. 155–156.
- M. Raynaud compares Swan terms under finite direct image in *Caractéristique d'Euler–Poincaré
  d'un faisceau et cohomologie des variétés abéliennes*, Séminaire Bourbaki 286 (1965), §4,
  proof of Lemme 1, p. 134.
- J.-P. Serre computes the conductor of an induced representation in *Local Fields*,
  VI §2, Proposition 4 and its corollary, printed pp. 101–102.
