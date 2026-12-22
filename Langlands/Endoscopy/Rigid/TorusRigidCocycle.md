# Rigid cocycles from a section of `W → Γ`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §3.2 (the cocycles `Z¹(u → W, Z → G)`), the proof
of Lemma 3.3 (a cocycle `x · s(σ) ↦ φ(x) b(σ)` built from a section `s` and a splitting `b` of
`φ ∘ ξ_s`) and §4.6 (the homomorphism `u → S` attached to `ȳ ∈ Ȳ` and the cochain of the proof of
Theorem 4.8). The definitions are Kaletha's constructions written for the Library's carriers and
the theorems are their elementary properties.

The module builds on `Langlands.Endoscopy.Rigid.TransgressionProof` (the coordinate
`Transgression.coord` of `w = coord(w) · s(proj w)` and its lemmas `incl_coord`, `continuous_coord`,
`coord_mul`, `coord_incl`, and `IsAlgebraicHom.isLocallyConstant`) and on
`Langlands.Endoscopy.Rigid.TorusLevelEvaluation` (the evaluation `levelEval i λ` on
`Maps(Γ_{E/F}, Kˣ)`, its descent `levelEvalU`, and `levelHom i λ : u → S(K)`).

## Generic part

`G` is a commutative group with a Galois action and `Z ≤ G` a subgroup.

- `UExtension.SectionDatum W` bundles a continuous section `s` of `W → Γ` with the `u`-valued
  `2`-cocycle `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` (the data that `UExtension.IsCanonical` provides).
- `D.IsSplitting φ b` for `φ : u → G` and `b : Γ → G`: `φ(ξ_s(σ, τ)) = σ(b(τ)) · b(στ)⁻¹ · b(σ)`,
  i.e. `b` exhibits `φ ∘ ξ_s` as a coboundary in the convention of `IsTwoCoboundary`.
- `sectionCocycleFun D φ b w = φ(coord w) · b(proj w)`; `sectionCocycleFun_mul` is the cocycle
  identity for a Galois-equivariant `φ`, using `coord_mul`.
- `sectionCocycle D φ b hlc hb : RigidCocycle W G Z` for `φ ∈ Hom(u, Z)^Γ` (`InvariantHom`) and a
  locally constant splitting `b`: it is locally constant because `φ` is algebraic and the
  coordinate is continuous, and it restricts to `φ` on `u` because `b(1) = φ(ξ_s(1, 1))`
  (`IsSplitting.apply_one`) and `coord(x) = x · ξ_s(1, 1)⁻¹` (`coord_incl`).
- `sectionCocycle_apply` (its value), `coord_s` and `sectionCocycle_s` (its value at `s(σ)` is
  `b(σ)`), `restrictCocycle_sectionCocycle` (its restriction to `u` is `φ`).
- `sectionCocycle_congr`: the cocycle depends only on `φ` and `b`.
- `sectionCocycle_equiv_of_coboundary`: replacing `b(σ)` by `a⁻¹ b(σ) σ(a)` does not change the
  class in `RigidH1`; `sectionCocycle_eq_of_ratio`: the same when `b'(σ) b(σ)⁻¹ = a⁻¹ σ(a)`.
- `sectionCocycle_mul`: the class for `(φ₁ φ₂, b₁ b₂)` is the product of the classes.
- `IsSplitting.cocycle`: for `φ = 1` a splitting is a Galois `1`-cocycle;
  `sectionCocycle_eq_inflation`: its class is then the class of the inflated cocycle, and
  `inflation_eq_mk` computes `inflation W x` from any locally constant representative of `x`.
- `map_sectionCocycle`: for an equivariant `f : G → G'` carrying `Z` into `Z'`, `RigidH1.map`
  sends the class of `(φ, b)` to the class of `(f ∘ φ, f ∘ b)`.

## Tori

`S` is a commutative group scheme over `F`, `i = (E/F, n)` a level and `λ ∈ X_*(S)`.

- `levelConstMap i c` is the constant map `Γ_{E/F} → Kˣ` with value `c`;
  `levelEval_levelConstMap`: `Ψ_λ` kills it when `∑_b bλ = 0`.
- `D.IsLevelSplitting i α` for `α : Γ → Maps(Γ_{E/F}, Kˣ)`: for all `σ, τ` the map
  `σ(α(τ)) · α(στ)⁻¹ · α(σ)` is a representative in `R_{E/F}[n](K)` of the image of `ξ_s(σ, τ)` in
  `u_{E/F,n}(K)`, times a constant map. Modulo constants this says that `α` splits the image of
  `ξ_s` in `Maps(Γ_{E/F}, Kˣ)/Kˣ`, the cochain of the proof of Theorem 4.8.
- `isSplitting_levelEval`: for `λ` fixed by `Gal(K/E)` with `∑_b bλ = 0`, the cochain
  `σ ↦ Ψ_λ(α(σ))` splits `levelHom i λ ∘ ξ_s`.
- `levelInvariantHom i λ … Z hZ` is `levelHom i λ` as an element of `Hom(u, Z)^Γ`
  (`levelInvariantHom_val`), given that its values lie in `Z`.
- `levelCocycle D i λ … α hlc hα` is the rigid cocycle `x · s(σ) ↦ Ψ_λ(x) · Ψ_λ(α(σ))`
  (`levelCocycle_apply`); `restrictCocycle_levelCocycle`: its restriction to `u` is `levelHom i λ`.
- `levelEval_order_zsmul_eq_one`: `Ψ_{nμ}` is trivial on `R_{E/F}[n](K)`.
  `levelHom_mem_pointSubgroup`: for a valid torus object `[Z → S]` and `q(λ) = n ȳ`, the values of
  `levelHom i λ` lie in `Z(K) = ker q` (by `TorusObject.IsValid.ker`).
- `isLevelFixed_latticeMap`, `isLevelNormZero_latticeMap`: the two conditions on `λ` pass to
  `f_*(λ)` for `f : S → S'`; `affinePointsTarget_levelHom`: `f ∘ levelHom i λ = levelHom i f_*(λ)`.
- `map_levelCocycle`: `RigidH1.map` along `f` sends the class of `levelCocycle` for `λ` to the
  class of `levelCocycle` for `f_*(λ)` with the same `α`.
