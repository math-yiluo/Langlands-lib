# Reduction of the finite direct image step of the finite-coefficient Euler characteristic formula

Module `Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction`.

## Statement

`Langlands.Henniart.Laumon.TorsionFinitePushforwardReductionStatement`:

`TorsionFinitePushforwardInputStatement → TorsionFinitePushforwardStatement`.

The theorem `Langlands.Henniart.Laumon.torsionFinitePushforwardReduction` proves it (through
`torsionFinitePushforwardStatement_of_inputs`). The module states the four inputs, collected in
`TorsionFinitePushforwardInputStatement`, and does not prove them.

## The target

`Langlands.Henniart.Laumon.TorsionFinitePushforwardStatement` (module
`Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaSteps`; Raynaud 1965, §4, Lemme 1)
concerns a finite morphism `f : Y ⟶ X` of proper smooth integral curves over a finite field `k`,
étale over a nonempty open `U ⊆ X` with nonempty preimage `V = f⁻¹(U)`, a finite field `Λ` with
`ringChar Λ ≠ ringChar k`, and a finite locally constant étale sheaf `G` of `Λ`-modules on `V`.
It states that `TorsionEulerPoincareFormulaHolds` holds for `G` on `V ⊆ Y` if and only if it holds
for `(f|_U)_* G` on `U ⊆ X`. The formula for a sheaf `F` on an open `U` of `X` is

`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`,

with `torsionCompactEulerCharacteristic`, `torsionGenericRank`, `constantTorsionSheaf`,
`Scheme.Hom.degreeOver` and `torsionPointSwan` of `Langlands.Correspondence.Laumon.EulerPoincare`,
the sum running over the closed points (`finitePoints`) of `X` outside `U`.

## The four inputs

Throughout, `n = [K(Y) : K(X)]` is `Module.finrank` for the algebra structure given by
`Scheme.Hom.functionFieldMap`, `e_y` is `Scheme.Hom.ramificationIndex` and `δ_y` is
`curveDifferentExponent` (the exponent of the different of `f` at `y`).

* `TorsionCompactCohomologyFiniteLowerStarStatement`. Let `a : S ⟶ Spec k` and
  `b : T ⟶ Spec k` be quasi-compact morphisms with compactifications (`HasCompactification`) to
  the spectrum of a field `k`, `g : T ⟶ S` a finite morphism with `g ≫ a = b`, and `Λ` a finite
  field with `ringChar Λ ≠ ringChar k`. For every étale sheaf `G` of `Λ`-modules on `T` and every
  `i : ℤ`, there is an isomorphism `H^i_c(S_k̄, g_* G) ≅ H^i_c(T_k̄, G)` of `Λ`-modules
  (`torsionCompactCohomology` for `a` and for `b`). Mathematically: a finite morphism is proper,
  so `Rg_! = Rg_*`, and `g_*` is exact, so `Rg_* G = g_* G`; finite direct images commute with
  the base change to `k̄`; and `Ra_! ∘ Rg_! = Rb_!`. This is Raynaud's degeneration of the
  Leray spectral sequence for the finite morphism `f`.
* `TorsionGenericRankFiniteLowerStarStatement`. Let `f : D ⟶ C` be a finite morphism of integral
  schemes, `U ⊆ C` a nonempty open with nonempty preimage such that `f|_U : f⁻¹(U) ⟶ U` is
  étale, and assume `f` maps the generic point of `D` to that of `C`, so that `K(D)` is a
  `K(C)`-algebra. For every field `Λ` and every étale sheaf `G` of `Λ`-modules on `f⁻¹(U)`,
  `rank((f|_U)_* G) = [K(D) : K(C)] · rank(G)`. Mathematically: the generic fibre of the finite
  étale morphism `f|_U` is `Spec K(D)`, so above a geometric generic point of `U` lie
  `[K(D) : K(C)]` geometric points of `f⁻¹(U)`, all above its generic point; the stalk of a finite
  direct image at a geometric point is the direct sum of the stalks at the geometric points above
  it. (If the stalks are infinite-dimensional both sides are `0`.) Raynaud writes this as
  `cl_R(A_η̄) = [K' : K] cl_R(A'_η̄')`.
* `TorsionOpenCurveRiemannHurwitzStatement`. With `f`, `U`, `V`, `Λ` as in the target,
  `χ_c(V_k̄, Λ) = n · χ_c(U_k̄, Λ) - Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`, the sum over the closed
  points of `Y` outside `V`. Mathematically: removing finitely many closed points lowers the
  Euler characteristic by the number of geometric points removed, so
  `χ_c(V_k̄, Λ) = χ(Y_k̄, Λ) - Σ_{y ∉ V} deg(y)` and
  `n · χ_c(U_k̄, Λ) = n · χ(X_k̄, Λ) - Σ_{y ∉ V} e_y deg(y)` (by `Σ_{y ↦ z} e_y f_y = n` and
  `deg(y) = f_y deg(z)`); the Hurwitz formula `χ(Y_k̄) = n · χ(X_k̄) - Σ_y deg(y) δ_y` (the sign as
  in `CurveRiemannHurwitzDifferentStatement`), in which `δ_y = 0` for `y ∈ V` because `f` is
  étale there, gives the difference.
* `TorsionPointSwanFiniteLowerStarStatement`. Let `f : Y ⟶ X` be a finite morphism of smooth
  separated quasi-compact integral curves of finite type over a finite field `k`, étale over a
  nonempty open `U` with nonempty preimage `V`, `Λ` a finite field with `ringChar Λ ≠ ringChar k`
  and `G` a finite locally constant étale sheaf of `Λ`-modules on `V` of rank `r`. At every
  closed point `z ∉ U` of `X`,
  `deg(z) · sw_z((f|_U)_* G) = Σ_{y ↦ z} deg(y) · (sw_y(G) + (δ_y + 1 - e_y) · r)`, the sum over
  the closed points of `Y` above `z`. Mathematically: the local Galois module of
  `(f|_U)_* G` at `z` is `⊕_{y ↦ z} Ind_{L_y}^{K_z} M_y` (Mackey), with `K_z`, `L_y` the
  completions and `M_y` the local Galois module of `G` at `y`, and `deg(y) = f_y deg(z)` with
  `f_y` the residue degree of `L_y/K_z`. It remains to see, for a finite separable extension
  `L/K` of such local fields and a finite-dimensional representation `M` of the Galois group of
  `L` over `Λ` (of characteristic `ℓ` different from the residue characteristic `p`),
  `sw_K(Ind_L^K M) = f_{L/K} · (sw_L(M) + (δ_{L/K} + 1 - e_{L/K}) · dim M)`.
  - *Reduction to an algebraically closed residue field.* The Swan conductor depends only on the
    restriction to the inertia group `I_K`. By Mackey, `Ind_L^K M` restricted to `I_K` is the
    direct sum, over the `f_{L/K}` elements of `G_K / I_K G_L` (the double cosets
    `I_K \ G_K / G_L`, as `I_K` is normal), of conjugates of `Ind_{I_L}^{I_K} M`; conjugation by
    `G_K` preserves the ramification filtration of `I_K`, so these summands have equal Swan
    conductors. Over the completion `K'` of the maximal unramified extension of `K`, whose residue
    field is algebraically closed, `LK'/K'` has degree `e_{L/K}` and different exponent
    `δ_{L/K}`. So the formula follows from its case `f_{L/K} = 1`, `e_{L/K} = [L : K]`.
  - *Algebraically closed residue field.* This is Raynaud, §1, Proposition 1 (c):
    `sw_K(Ind_L^K M) = sw_L(M) + (d(L/K) + 1 - [L : K]) · dim M`, with `d(L/K)` the valuation of
    the discriminant, here equal to `δ_{L/K}`. Raynaud's argument is modular. Let `G = Gal(L'/K)`
    for a finite Galois extension `L'` of `K` containing `L` through which `M` and `Ind M` act,
    and `H = Gal(L'/L)`. The Swan conductor of a representation `N` of `G` over `Λ` is the
    `Λ`-dimension of `Hom_G(P_G, N)`, where Serre's Swan module `P_G` is the projective
    `ℤ_ℓ[G]`-module with character `a_G - u_G` (the Artin character minus the augmentation
    character). Serre's restriction identity (*Local Fields*, VI §2, Proposition 4) is
    `a_G|_H = v_K(𝔡_{L/K}) · r_H + f_{L/K} · a_H` for the Artin characters, with `r_H` the
    regular character and `v_K(𝔡_{L/K}) = f_{L/K} · δ_{L/K}` the valuation of the discriminant.
    Here it reads `a_G|_H = a_H + d(L/K) · r_H`, and since `u_G|_H = u_H + ([L : K] - 1) · r_H`,
    `(a_G - u_G)|_H = (a_H - u_H) + (d(L/K) + 1 - [L : K]) · r_H`. Hence
    `P_G|_H ≅ P_H ⊕ ℤ_ℓ[H]^{d(L/K) + 1 - [L : K]}` (projective `ℤ_ℓ[H]`-modules are determined
    by their characters), and Frobenius reciprocity
    `Hom_G(P_G, Ind_H^G M) ≅ Hom_H(P_G|_H, M)` gives the formula.

  Serre's Corollary, on the Artin conductor of an induced ordinary representation, is not
  applied to `M` itself: the tame part `codim M^{I}` of the Artin conductor of a representation
  over `Λ` is not determined by its Brauer character, whereas the Swan module argument only
  pairs projective modules with `M`.

`TorsionFinitePushforwardInputStatement` is the conjunction of the four.

The first two inputs are stated for general schemes because their proofs use nothing about
curves. The fourth does not assume the curves proper, since the local computation does not use
properness.

## Further results

* `Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict`: let `f : Y ⟶ X` be a finite
  morphism of integral schemes and `U ⊆ X` an open with nonempty preimage such that `f|_U` is
  étale. Then `f` maps the generic point of `Y` to the generic point of `X`.
* `finsum_notMem_finsum_fibre`: for a morphism `f : Y ⟶ X` over a field `k` that is finite, with
  `X` integral, smooth of relative dimension `1`, locally of finite type and quasi-compact over
  `k`, and `U ⊆ X` a nonempty open,
  `Σ_{z ∉ U} Σ_{y ↦ z} g(y) = Σ_{y ∉ f⁻¹(U)} g(y)` for every function `g` on the points of `Y`
  with finite residue field (`Scheme.finitePoints`) with values in a commutative additive monoid.
  All three sums run over points with finite residue field: `z` over such points of `X`, `y` over
  such points of `Y`. The field `k` need not be finite. When `k` is finite and `X`, `Y` are
  locally of finite type over `k` (as in the target), the points with finite residue field are
  exactly the closed points, and the identity regroups a sum over the closed points of `Y`
  outside `f⁻¹(U)` by the fibres above the closed points of `X` outside `U`.
* `torsionCompactEulerCharacteristic_lowerStar`: from the first input,
  `χ_c(U_k̄, (f|_U)_* G) = χ_c(V_k̄, G)` for every étale sheaf `G` of `Λ`-modules on `V`, in the
  setting of the target.

## Proofs

* `Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict`. An étale morphism is open, so the
  image of `f|_U` is a nonempty open subset of `U`, hence of `X`, and contains the generic point
  of `X`. A point of `Y` mapping to the generic point of `X` under a finite morphism is the generic
  point of `Y` (`Scheme.Hom.eq_genericPoint_of_apply_eq` of
  `Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`).
* `finsum_notMem_finsum_fibre`. The complement of the nonempty open `U` in `X` is finite
  (`finite_compl_of_smoothOfRelativeDimension_one`), so the points of `X` with finite residue
  field outside `U` form a finite set. The inner sums are finset sums over the fibres
  `fibreFinset f z` of points of `Y` with finite residue field (`finsum_finitePoints_fibre_eq_sum`).
  The fibres are pairwise disjoint, and their union over `z ∉ U` is the set of points `y` of `Y`
  with finite residue field and `f(y) ∉ U`, since the image of a point with finite residue field
  has finite residue field (`Scheme.Hom.map_mem_finitePoints`: the residue field of `f(y)` embeds
  into that of `y`).
* `torsionCompactEulerCharacteristic_lowerStar`. The morphism `f|_U` is finite, and composed
  with the structure morphism of `U` it is the structure morphism of `V`. The first input gives
  isomorphic cohomology groups in each degree, hence equal dimensions, term by term in the
  alternating sum.
* `torsionFinitePushforwardStatement_of_inputs`. The generic point condition comes from
  `Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict`. Write `r = rank(G)`, `n` for the
  degree and `c_y = deg(y) · (δ_y + 1 - e_y)`. The first input rewrites `χ_c(U_k̄, (f|_U)_* G)` as
  `χ_c(V_k̄, G)`, the second rewrites the rank of `(f|_U)_* G` as `n r`. The fourth input,
  summed over `z ∉ U` and regrouped by `finsum_notMem_finsum_fibre`, rewrites the Swan sum of
  `(f|_U)_* G` as `Σ_{y ∉ V} deg(y) sw_y(G) + r · Σ_{y ∉ V} c_y`. The third input rewrites
  `n · χ_c(U_k̄, Λ)` as `χ_c(V_k̄, Λ) + Σ_{y ∉ V} c_y`. After these rewrites the formula for
  `(f|_U)_* G` on `U` reads
  `χ_c(V_k̄, G) = r · χ_c(V_k̄, Λ) + r · Σ c_y - Σ deg(y) sw_y(G) - r · Σ c_y`, which is the
  formula for `G` on `V`; `linarith` proves both directions.

## Source

M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286 (1965), §4, Lemme 1 and its proof, printed pp. 133–134
(PDF pp. 6–7), and §1, Proposition 1 (c), printed p. 131 (Swan conductor of an induced module).
Raynaud's proof consists of the four steps above: the Leray spectral sequence degenerates because
`f` is finite, the generic ranks multiply by `[K' : K]`, the formula of Hurwitz relates the
Euler characteristics, and Proposition 1 (c) relates the Swan conductors. The third and fourth
inputs are stated here in the form used in the proof: the Hurwitz formula after removing the
points outside `U` and `V`, and Proposition 1 (c) at the points of `Y` above one closed point of
`X`. Raynaud's Proposition 1 is stated for an algebraically closed residue field; the residue
degree `f_y` enters through the reduction to the inertia group described above. J.-P. Serre,
*Local Fields*, Ch. VI §2, Proposition 4 (printed p. 101), gives the restriction of the Artin
character to a subgroup, which Raynaud's proof of Proposition 1 (c) uses.
