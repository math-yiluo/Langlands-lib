# Reduction of the Swan conductor of a finite étale direct image

Module `Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`.

## Statement

`Langlands.Henniart.Laumon.TorsionPointSwanFiniteLowerStarReductionStatement`:

`TorsionGenericModuleFiniteLowerStarStatement → TorsionInducedCompletionSwanStatement →
TorsionPointSwanFiniteLowerStarStatement`,

the second hypothesis for Galois modules in universe `u + 1`. The theorem
`Langlands.Henniart.Laumon.torsionPointSwanFiniteLowerStarReduction` proves it (through
`torsionPointSwanFiniteLowerStar_of_inputs`). The module states the two hypotheses and does not
prove them.

## The target

`TorsionPointSwanFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction`) is the Swan conductor step
of Raynaud's finite direct image lemma (Raynaud 1965, §4, Lemme 1). Let `f : Y ⟶ X` be a finite
morphism of smooth separated quasi-compact integral curves of finite type over a finite field `k`,
étale over a nonempty open `U` with nonempty preimage `V = f⁻¹(U)`, let `Λ` be a finite field with
`ringChar Λ ≠ ringChar k` and `G` a finite locally constant étale sheaf of `Λ`-modules on `V` of
rank `r`. At every closed point `z ∉ U` of `X`,

`deg(z) · sw_z((f|_U)_* G) = Σ_{y ↦ z} deg(y) · (sw_y(G) + (δ_y + 1 - e_y) · r)`,

the sum over the closed points of `Y` above `z`, where `sw` is `torsionPointSwan`, `deg` is
`Scheme.Hom.degreeOver`, `δ_y` is `curveDifferentExponent` and `e_y` is
`Scheme.Hom.ramificationIndex`. The proof here does not use the hypothesis
`ringChar Λ ≠ ringChar k`.

## Definitions

* `coinducedSubgroup j N`, `coinducedTranslate j N g`, `coinducedAction j N`. For a group
  homomorphism `j : H →* G` and an action `N` of `H` on an abelian group, `coinducedAction j N` is
  the action of `G` on the abelian group of functions `f : G → N` with `f (j h * g) = h • f g` for
  all `h ∈ H`, `g ∈ G`, by right translation `(g • f) x = f (x * g)`: the coinduced module
  `Hom_{ℤ[H]}(ℤ[G], N)`. For an injective `j` with image of finite index it is isomorphic to the
  induced module `ℤ[G] ⊗_{ℤ[H]} N`.
* `cardinalSwan M κ φ`. For an action `M` of a group `Γ` on an abelian group, a finite field `κ`
  and a homomorphism `φ` from `Gal(κ((t))^sep / κ((t)))` to `Γ`,
  `cardinalSwan M κ φ = ∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt`, with `G^t` the upper ramification
  groups of `κ((t))` (`localAbsoluteUpperRamificationGroup`), `|·|` the cardinality (`Nat.card`)
  and `log` the natural logarithm. For a finite-dimensional vector space `M` over a finite field
  `Λ`, `log (|M| / |M^{φ(G^t)}|) = log |Λ| · dim_Λ (M / M^{φ(G^t)})`, so `cardinalSwan` is
  `log |Λ|` times the Swan conductor. It is defined for any finite module, of any order.
* `torsionGenericModule Λ F`. For an étale sheaf `F` of modules over a commutative ring `Λ` on a
  nonempty open `U` of an integral scheme `C`: the fibre of the pullback of `F` along the generic
  point `Spec K(C) → U` (`curveGenericPoint`) at the geometric point `Spec K(C)^sep → Spec K(C)`,
  with its action of `Gal(K(C)^sep / K(C))` (`Scheme.galoisPoint`, `sheafFiberAction`), as an
  abelian group. It is built as the Library's `torsionBoundaryModule` is, with the generic point
  in place of the punctured henselian neighbourhood of a place.

## The two inputs

* `TorsionGenericModuleFiniteLowerStarStatement`. Let `f : Y ⟶ X` be a finite morphism of integral
  schemes, `U ⊆ X` a nonempty open with nonempty preimage `V` such that `f|_U : V ⟶ U` is étale,
  and assume that `f` maps the generic point of `Y` to that of `X` (`hgen`), so that `K(Y)` is a
  `K(X)`-algebra through `Scheme.Hom.functionFieldMap`. Let `τ : K(Y)^sep ≃+* K(X)^sep` be a ring
  isomorphism with `τ(a) = a` for `a ∈ K(X)` (`hτ`). For every commutative ring `Λ` and every étale
  sheaf `G` of `Λ`-modules on `V` there is an isomorphism of actions of `Gal(K(X)^sep / K(X))` on
  abelian groups

  `torsionGenericModule Λ ((f|_U)_* G) ≅ coinducedAction (galoisTransportHom τ hτ)
  (torsionGenericModule Λ G)`,

  where `galoisTransportHom τ hτ : Gal(K(Y)^sep / K(Y)) →* Gal(K(X)^sep / K(X))` (module
  `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`) is `σ ↦ τ σ τ⁻¹`. Mathematically:
  `f|_U` is finite, so `(f|_U)_*` commutes with every base change, in particular with the
  pullback to `Spec K(X)`. The generic fibre of `f` is `Spec K(Y)`, since `K(X) ⊗ 𝒪(f⁻¹(W))` is a
  domain finite over the field `K(X)` for affine `W`. The fibre of a finite direct image at the
  geometric point `Spec K(X)^sep` is therefore the direct sum of the stalks of `G` over the
  `K(X)`-embeddings `ι : K(Y) → K(X)^sep`, permuted by `Gal(K(X)^sep / K(X))`. These embeddings
  form one orbit, that of `ι₀ = τ|_{K(Y)}`, whose stabilizer is the image of
  `galoisTransportHom τ hτ`, and the stalk of `G` at `ι₀` is the generic Galois module of `G`
  transported along `τ`. A direct sum of this form is the induced module, isomorphic to the
  coinduced one because the image has finite index `[K(Y) : K(X)]`. The statement holds for every
  sheaf, without finiteness or torsion conditions.
* `TorsionInducedCompletionSwanStatement`. Let `f : Y ⟶ X` be a finite morphism of smooth
  separated quasi-compact integral curves of finite type over a finite field `k`, with `hgen` as
  above and `K(Y) / K(X)` separable, and `τ`, `hτ` as above. For every finite discrete
  `Gal(K(Y)^sep / K(Y))`-module `N` (stabilizers open, `Action.IsDiscreteModule`), every closed
  point `x` of `X` with a completion choice `cx` and every family `cy` of completion choices at
  the closed points of `Y` (`PointCompletionChoice`),

  `deg(x) · sw_x(CoInd N) = Σ_{y ↦ x} deg(y) · (sw_y(N) + (δ_y + 1 - e_y) · log |N|)`,

  with `CoInd N = coinducedAction (galoisTransportHom τ hτ) N`, `sw_x` the cardinality Swan
  conductor through the isomorphism `φ` of the completion datum of `cx` followed by the inclusion
  of `Gal(K(X)^sep / K_Q)` into `Gal(K(X)^sep / K(X))` (`AlgEquiv.restrictScalarsHom`), and `sw_y`
  likewise through `cy y`. Mathematically:
  - *Local decomposition.* By Mackey's formula, the restriction of `CoInd N` to the decomposition
    group `D_x ≅ Gal(K_x^sep / K_x)` of the completion `K_x` is the direct sum, over the double
    cosets `D_x \ Gal(K(X)^sep / K(X)) / Gal(K(Y)^sep / K(Y))`, that is over the closed points `y`
    above `x`, of the modules coinduced from `Gal(L_y^sep / L_y)` to `Gal(K_x^sep / K_x)`, with
    `L_y` the completion of `K(Y)` at `y` and `N` restricted to the decomposition group at `y`.
    The extension `L_y / K_x` has ramification index `e_y`, different exponent `δ_y` (the
    different is preserved by completion, Serre, *Local Fields*, III §4, Proposition 10) and
    residue degree `f_y` with `deg(y) = f_y · deg(x)`. The cardinality Swan conductor is additive
    in direct sums (cardinalities and fixed points multiply), and does not depend on the choice of
    completion datum or of decomposition group within its conjugacy class (an isomorphism of
    complete discretely valued fields preserves the upper ramification filtration, and an
    element `g` maps `M^{G^t}` bijectively onto `M^{g G^t g⁻¹}`). It remains to see, for a
    finite separable extension `L / K` of local fields with finite residue fields, `G = Gal(K^sep / K)`,
    `H = Gal(K^sep / L)` and a finite discrete `H`-module `N`,
    `sw_K(CoInd_H^G N) = f_{L/K} · (sw_L(N) + (δ_{L/K} + 1 - e_{L/K}) · log |N|)`.
  - *Local computation.* For every `t > 0`, `G^t` is normal in `G`, so the invariants of the
    coinduced module are `(CoInd_H^G N)^{G^t} ≅ ⊕_{G^t \ G / H} N^{G^t ∩ H}` (Mackey's formula and
    Shapiro's isomorphism for invariants, an identity of sets that needs no hypothesis on the
    order of `N`), with `a(t) = [G : G^t H]` summands, and `G^t ∩ H = H^{ψ_{L/K}(t)}` (Serre,
    *Local Fields*, IV §1, Proposition 2 for lower numbering and §3, Proposition 15 and Remark 2
    for the transitivity of `ψ`). Hence
    `log |CoInd N| - log |(CoInd N)^{G^t}| = (n - a(t)) log |N| + a(t) (log |N| - log |N^{H^{ψ(t)}}|)`
    with `n = [L : K] = e f`. The first term integrates to `f (δ + 1 - e) log |N|`: the integral
    `∫_0^∞ (n - a(t)) dt` is the Swan conductor of the permutation representation `ℂ[G/H]`, whose
    Artin conductor is `v_K(𝔡_{L/K}) = f δ` (Serre, *Local Fields*, VI §2, Corollary to
    Proposition 4, for the trivial character) and whose inertia invariants have dimension `f`.
    In the second term substitute `t = φ_{L/K}(s)`: from the formulas for the derivatives of `φ`
    and `ψ` in a Galois closure, `a(φ(s)) · φ'(s) = f` for all but finitely many `s`, so the
    second term integrates to `f · sw_L(N)`.

## Further results

* `cardinalSwan_congr`: isomorphic actions have the same cardinality Swan conductor.
* `specAlgebraMap_curveGenericPoint_eq_henselianPoint`, `torsionGenericBoundaryEquiv`,
  `torsionGenericBoundaryEquiv_ρ`: the geometric generic point `Spec K(C)^sep → U` factors
  through the punctured henselian neighbourhood `henselianPoint C U W Q` of every place `Q`, so
  the generic Galois module and the local Galois module `torsionBoundaryModule Λ F Q` are the same
  abelian group, and the action of `σ ∈ Gal(K(C)^sep / K_Q)` on the second is the action of `σ`,
  viewed in `Gal(K(C)^sep / K(C))`, on the first.
* `torsionCompletionSwan_eq_cardinalSwan`: for a field `Λ` and a completion datum `D` at `Q`,
  `torsionCompletionSwan Λ F D = cardinalSwan (torsionGenericModule Λ F) D.κ φ_D / log |Λ|`,
  with `φ_D` the isomorphism `D.φ` followed by the inclusion of the decomposition group.
* `natCard_torsionGenericModule`: for a finite field `Λ` and a finite locally constant sheaf `F`,
  `|torsionGenericModule Λ F| = |Λ| ^ rank(F)` (`torsionGenericRank`).
* `isSeparable_functionField_of_etale_morphismRestrict`: let `f : D ⟶ C` be a morphism of
  integral schemes mapping generic point to generic point, and `U ⊆ C` an open with nonempty
  preimage such that `f|_U` is étale. Then `K(D) / K(C)` is separable.
* `exists_separableClosure_ringEquiv`: for a separable extension `KY / KX` there is a ring
  isomorphism `τ : KY^sep ≃+* KX^sep` with `τ(a) = a` for `a ∈ KX`.

## Proofs

* `cardinalSwan_congr`. An isomorphism `e : M ≅ M'` gives an additive bijection commuting with
  the actions. It preserves cardinalities and maps the fixed points of each subgroup bijectively
  onto those of `M'`, so the integrands agree.
* `torsionGenericBoundaryEquiv` is `galoisFiberConj` (module
  `Langlands.Correspondence.Laumon.TorsionBoundaryConjugation`) for the identity isomorphism of
  `Spec K(C)^sep` and the factorization `specAlgebraMap_henselianPoint`, and
  `torsionGenericBoundaryEquiv_ρ` is `galoisFiberConj_presheafFiberAct`.
* `torsionCompletionSwan_eq_cardinalSwan`. `torsionGenericBoundaryEquiv` identifies the
  cardinalities and the fixed points of the upper ramification groups in the integrands; then
  `log_{|Λ|} a = log a / log |Λ|` and the division comes out of the integral.
* `natCard_torsionGenericModule`. The generic Galois module is the stalk of `F` at the geometric
  generic point (`galoisFiberUpperStarIso`), a finitely generated, hence finite-dimensional,
  `Λ`-vector space because `F` is finite locally constant; its cardinality is `|Λ|^dim`
  (`Module.natCard_eq_pow_finrank`), and the dimension is `torsionGenericRank`.
* `isSeparable_functionField_of_etale_morphismRestrict`. The composite `f⁻¹(U) → D → C` is
  formally unramified and locally of finite type, so its function field extension is separable
  (`isSeparable_functionFieldMap`, module `Langlands.Correspondence.Laumon.SplitCoverTrivial`).
  The open immersion `f⁻¹(U) → D` identifies `K(D)` with `K(f⁻¹(U))` as `K(C)`-algebras
  (`functionFieldMap_comp`).
* `exists_separableClosure_ringEquiv`. `KY^sep` is separable over `KX` (transitivity of
  separability) and separably closed, so it is a separable closure of `KX`; take the
  `KX`-isomorphism `IsSepClosure.equiv` to `KX^sep`.
* `torsionPointSwanFiniteLowerStar_of_inputs`. Let `f`, `U`, `Λ`, `G`, `z` be as in the target,
  `V = f⁻¹(U)`. The generic point condition comes from
  `Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict`, the separability of `K(Y) / K(X)`
  from `isSeparable_functionField_of_etale_morphismRestrict`, and `τ` from
  `exists_separableClosure_ringEquiv`. Let `N` be the generic Galois module of `G`. It is finite
  with `log |N| = r · log |Λ|` (`natCard_torsionGenericModule`; `|Λ| > 1`), and discrete
  (`Scheme.isDiscreteModule_galoisPoint`). Completion choices exist at every closed point
  (`pointCompletionChoiceExistence`); `torsionPointSwan` evaluates `torsionCompletionSwan` at the
  chosen one. The second input, for `N` and these choices, gives
  `deg(z) · sw_z(CoInd N) = Σ_{y ↦ z} deg(y) (sw_y(N) + (δ_y + 1 - e_y) log |N|)` for the
  cardinality Swan conductors. By `torsionCompletionSwan_eq_cardinalSwan`,
  `sw_y(G) = sw_y(N) / log |Λ|`, and, with the isomorphism of the first input and
  `cardinalSwan_congr`, `sw_z((f|_U)_* G) = sw_z(CoInd N) / log |Λ|`. Dividing the identity by
  `log |Λ| > 0` and writing the sums over the fibre as finite sums
  (`finsum_finitePoints_fibre_eq_sum`) gives the target.

## Sources

* M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), §4, proof of Lemme 1, printed p. 134 (PDF p. 7),
  which compares the local terms of `f_* A'` at `x` with those of `A'` at the points above `x`
  through §1, Proposition 1 (c), printed p. 131 (Swan conductor of an induced module). Raynaud
  proves Proposition 1 (c) for `ℓ`-torsion modules, `ℓ` different from the residue
  characteristic, with Serre's Swan module. The cardinality form of the Swan conductor used
  here allows the elementary counting argument above, valid for every finite module.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979: III §4,
  Proposition 10, printed p. 52 (the different and completion); IV §1, Proposition 2, printed
  p. 62 (lower numbering of a subgroup); IV §3, Propositions 14, 15 and Remark 2, printed
  pp. 74–75 (Herbrand's theorem, transitivity of `φ` and `ψ`); VI §2, Proposition 4 and its
  Corollary, printed pp. 101–102 (Artin conductor of an induced representation).
