# Two completion data at one place give the same ramification filtration

`PlaceCompletionDatum C W Q` in [`EulerPoincare`](EulerPoincare.md) is a completion of the
decomposition field `K_Q` of a place `Q` of `K(C)^sep`. It consists of:

- a finite field `κ` and a dense ring embedding `ι₀ : K_Q → κ((t))`;
- an extension `ι : K(C)^sep → κ((t))^sep` of `ι₀`;
- an isomorphism of topological groups `φ : Gal(κ((t))^sep / κ((t))) ≃ Gal(K(C)^sep / K_Q)`
  (Krull topologies) with `ι ∘ φ(σ) = σ ∘ ι`;
- the condition that the valuation `v` of `κ((t))^sep` (the unique extension of the `t`-adic
  valuation) satisfies `v(ι b) ≤ 1` on the integral closure `B` of `Γ(C, W)`, with `v(ι b) < 1`
  exactly for `b ∈ Q`.

The torsion Swan conductor `torsionCompletionSwan Λ F D` uses the images under `D.φ` of the
upper ramification groups of `κ((t))`. This module proves that these images, and hence the Swan
conductor, do not depend on the datum `D` at a fixed place `Q`.

Mathematically this is the uniqueness of the completion of a valued field together with the
fact that the upper numbering filtration is defined by the valuation alone (Serre, *Local
Fields*, II §3, Theorem 1 and Corollary 4, pp. 30–31; IV §3).

## Hypotheses

The statements about completion data assume:

- `C` is an integral scheme and `W` a nonempty open of `C`;
- `Γ(C, W)` is a Dedekind domain (`IsDedekindDomain`) whose fraction field is `K(C)`
  (`IsFractionRing Γ(C, W) C.functionField`; for an affine open this is Mathlib's
  `functionField_isFractionRing_of_isAffineOpen`);
- `Q` is a prime ideal of `B`;
- some nonzero `r ∈ Γ(C, W)` lies in `Q`.

For a closed point of a smooth curve and a maximal ideal `Q` above it, as in
`PointCompletionChoice`, these hold.

## Statements

Generic lemmas:

- `exists_ringEquiv_sepClosure_extending`: an isomorphism of fields `e : K ≃ K'` extends to an
  isomorphism of separable closures `Ω ≃ Ω'`.
- `exists_galois_intertwining`: let `E / F` be normal, `g, f : E → Ω'` two embeddings that agree
  on `F` through a map `j : F → K'`, and `φ : Gal(Ω' / K') ≃ Gal(E / F)` an isomorphism with
  `g ∘ φ(σ) = σ ∘ g`. Then `f = σ ∘ g` for some `σ ∈ Gal(Ω' / K')`.
- `exists_ne_zero_valuation_lt_of_denseRange`: a dense subfield of a nontrivially valued field
  has nonzero elements of arbitrarily small valuation.
- `comap_nhds_zero_le`, `uniformity_comap_ringHom`, `uniformSpace_comap_eq`: let `i : F → K` and
  `i' : F → K'` be dense embeddings into valued fields (valuative topology, uniform additive
  group, nontrivial valuation) with `i a ≤ᵥ i b ↔ i' a ≤ᵥ i' b` for all `a, b`. Then the
  uniform structures they induce on `F` coincide.
- `exists_ringEquiv_of_denseRange` (uniqueness of completions): if moreover `K` and `K'` are
  complete topological rings, there is a ring isomorphism `e : K ≃ K'`, continuous in both
  directions, with `e ∘ i = i'`.
- `vle_iff_of_continuous`: a continuous ring isomorphism of nonarchimedean local fields
  preserves the valuation relation.
- `valuation_le_one_of_integral_center`, `valuation_isEquiv_of_integral_center`: let `R` be a
  Dedekind domain with fraction field `K`, `Ω / K` separable algebraic, `B` the integral closure
  of `R` in `Ω`, and `Q` a prime of `B` containing the image of a nonzero `r ∈ R`. Two valuations
  of `Ω` that are at most `1` on `B` and less than `1` exactly on `Q` are equivalent.

Completion data (namespace `PlaceCompletionDatum`), for `D, D' : PlaceCompletionDatum C W Q`:

- `sepValuation D`: the valuation `v ∘ D.ι` of `K(C)^sep`.
- `sepValuation_isEquiv`: `sepValuation D` and `sepValuation D'` are equivalent valuations, by
  `valuation_isEquiv_of_integral_center` and the `integral` conditions of `D` and `D'`.
- `vle_iff_sepValuation`: for one datum `D` and `a, b ∈ K_Q`, the comparison
  `D.ι₀ a ≤ᵥ D.ι₀ b` in `κ((t))` holds exactly when `sepValuation D a ≤ sepValuation D b`.
- `ι₀_vle_iff`: for two data, `D.ι₀ a ≤ᵥ D.ι₀ b ↔ D'.ι₀ a ≤ᵥ D'.ι₀ b` for `a, b ∈ K_Q`, by
  applying `vle_iff_sepValuation` to `D` and to `D'` and using `sepValuation_isEquiv`.
- `exists_semilinear`: there are a ring isomorphism `e : κ((t)) ≃ κ'((t'))` preserving the
  valuation relation and a ring isomorphism `τ : κ((t))^sep ≃ κ'((t'))^sep` with
  `τ ∘ algebraMap = algebraMap ∘ e` and `τ ∘ D.ι = D'.ι`.
- `φ_semilinearAutCongr`: for such `e` and `τ`, `D'.φ (τ σ τ⁻¹) = D.φ σ`.
- `map_φ_eq_of_semilinear`: subgroups matched by conjugation by `τ` have the same images under
  `D.φ` and `D'.φ`.
- `map_localAbsoluteUpperRamificationGroup_eq`: for every `v : ℝ`, the image of the upper
  ramification group `G^v` of `κ((t))` under `D.φ` equals the image of the upper ramification
  group of `κ'((t'))` under `D'.φ`.
- `map_closure_iSup_localAbsoluteUpperRamificationGroup_eq`: the same, for every predicate `p`
  on the reals, for the topological closure of the subgroup supremum
  `⨆ v, ⨆ (_ : p v), G^v` (for example `G^{u+}`, with `p v := u < v`). The groups `G^v` decrease
  in `v` (`Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_antitone` in
  [`GeneralAbsolute`](../../LocalFactor/Ramification/Herbrand/GeneralAbsolute.md)), so when some `v` satisfies `p` the
  supremum is the union of the nested groups `G^v` with `p v`; when no `v` satisfies `p` it is the
  trivial subgroup, which is closed.
- `map_localWildInertia_eq`: the same for wild inertia.

The Swan conductor:

- `torsionCompletionSwan_eq_of_datum`: for every field `Λ`, nonempty open `U` and étale sheaf
  `F` of `Λ`-modules on `U`, `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F D'`.

## The statement `TorsionCompletionSwanDatumIndependenceStatement`

`TorsionCompletionSwanDatumIndependenceStatement` (universe `u`) packages the last result as a
proposition. It quantifies over

- an integral scheme `C : Scheme.{u}` and a nonempty open `W` of `C` such that `Γ(C, W)` is a
  Dedekind domain whose fraction field is `K(C)`;
- a prime ideal `Q` of the integral closure `B` of `Γ(C, W)` in `K(C)^sep`, together with the
  hypothesis that `Q` contains the image of some nonzero `r ∈ Γ(C, W)`;
- a nonempty open `U` of `C`, a field `Λ : Type (u + 1)` and an étale sheaf `F` of
  `ModuleCat.{u + 1} Λ`-modules on `U`;
- two completion data `D, D' : PlaceCompletionDatum C W Q`,

and asserts `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F D'`. The hypotheses are
those listed above; the only difference from `torsionCompletionSwan_eq_of_datum` is that the
element `r` appears in an existential hypothesis. The coefficient field `Λ` and the stalks are
arbitrary: the compared values are those of the Lean cardinality integral defining
`torsionCompletionSwan` (see [`EulerPoincare`](EulerPoincare.md)), including its zero values for
infinite `Λ` or infinite stalks.

Mathematically, the place `Q` determines its decomposition field `K_Q` and the valuation of
`K_Q`. A completion datum is a completion of `K_Q` for this valuation, together with an embedding
of `K(C)^sep` into a separable closure of the completion and the induced identification of
Galois groups. Completions are unique up to isomorphism, the isomorphism extends to separable
closures compatibly with the embeddings, and the upper numbering filtration depends only on the
valued field (Serre, *Local Fields*, II §3, Theorem 1 and Corollary 4, pp. 30–31; IV §3). So the
images of the upper ramification groups in `Gal(K(C)^sep / K_Q)`, the fixed points of the local
Galois module and the Swan integral do not depend on the datum.

`torsionCompletionSwanDatumIndependence` proves the statement by applying
`torsionCompletionSwan_eq_of_datum` to the element `r` supplied by the hypothesis.

## Proofs

- **Separable closures.** Make `Ω'` a `K`-algebra through `e`. Then `Ω'` is separable over `K`
  (`Algebra.IsSeparable.of_equiv_equiv`) and separably closed, so `IsSepClosure.equiv` gives a
  `K`-isomorphism `Ω ≃ Ω'`.
- **Galois correction.** Make `Ω'` an `E`-algebra through `g`. Then `f` is an `F`-algebra map
  `E → Ω'`, and `AlgHom.restrictNormal'` gives `ρ ∈ Gal(E / F)` with `g ∘ ρ = f`. Take
  `σ = φ⁻¹(ρ)`.
- **Small elements.** Write `γ = v(r)` and pick `π` with `0 < v(π) < 1`, so `y = rπ` has
  `0 < v(y) < γ`. By density some `i'(c)` lies in the neighbourhood `{z : v(z − y) < v(y)}`, and
  then `v(i'(c)) = v(y)`.
- **Uniform structures.** The uniformity of a uniform additive group is the pullback of the
  neighbourhoods of `0` along `(x, y) ↦ y − x`, so it suffices to compare the pullbacks of the
  neighbourhoods of `0` along `i` and `i'`. A basic neighbourhood `{v' < γ}` of `K'` contains
  `{v' < v'(i'(c))}` for a small `c ≠ 0`. The relation hypothesis turns `{a : v(i a) < v(i c)}`,
  a neighbourhood of `0` pulled back from `K`, into `{a : v'(i' a) < v'(i' c)}`.
- **Uniqueness of completions.** Give `F` the uniform structure induced by `i`, which is also
  the one induced by `i'`. Both embeddings are then uniform inducings with dense range, and
  `IsDenseInducing.extendRingHom` extends each to a continuous ring map between `K` and `K'`. The
  two composites are continuous and are the identity on the dense image of `F`, so they are the
  identity.
- **Valuation preservation.** For `b ≠ 0`, `a ≤ᵥ b ↔ v(a/b) ≤ 1`.
  `Langlands.LocalField.mem_integers_map_iff_of_continuous` shows that a continuous ring map of
  nonarchimedean local fields preserves `v ≤ 1`.
- **Equivalent valuations.** Let `w, w'` be valuations of `Ω` centred at `Q` and `w(x) ≤ 1`.
  The element `r` has `w(r) < 1`, so `exists_mul_eq_of_valuation_le_one` (in
  [`PlaceValuationLocalization`](PlaceValuationLocalization.md)) writes `x · b = a` with
  `a, b ∈ B` and `b ∉ Q`. Then `w'(b) = 1` and `w'(a) ≤ 1`, hence `w'(x) ≤ 1`. By symmetry the
  two valuations have the same valuation ring, so they are equivalent
  (`Valuation.isEquiv_iff_val_le_one`). For completion data, the `integral` conditions say that
  `v ∘ D.ι` and `v ∘ D'.ι` are centred at `Q`. On `K_Q`, the valuation of `κ((t))^sep` restricts to that of `κ((t))`
  (`closureValuation_extends`) and `ι` restricts to `ι₀`, which gives `ι₀_vle_iff`.
- **`exists_semilinear`.** Uniqueness of completions applied to `D.ι₀` and `D'.ι₀` gives `e`,
  continuous, hence valuation-preserving. Its extension `τ₁` to separable closures satisfies
  `τ₁ ∘ D.ι = D'.ι` on `K_Q`. The Galois correction with `g = D'.ι`, `f = τ₁ ∘ D.ι` and
  `φ = D'.φ` gives `σ` with `σ ∘ D'.ι = τ₁ ∘ D.ι`. Then `τ = σ⁻¹ ∘ τ₁` carries `D.ι` to `D'.ι`
  and still lies over `e`, because `σ` fixes `κ'((t'))`.
- **`φ_semilinearAutCongr`.** Apply the injective map `D'.ι` to both sides and use
  `ι ∘ φ(σ) = σ ∘ ι` for `D` and `D'`.
- **Ramification groups.** Conjugation by `τ` carries the upper ramification groups, the
  closures of their subgroup suprema over a predicate `p`, and wild inertia of `κ((t))` to those
  of `κ'((t'))`
  (`map_localAbsoluteUpperRamificationGroup_of_semilinear`,
  `map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear`,
  `map_localWildInertia_of_semilinear` in
  [`SemilinearTransport`](../../LocalFactor/Ramification/Herbrand/SemilinearTransport.md)). By
  `φ_semilinearAutCongr`, `D.φ = D'.φ ∘ (τ · τ⁻¹)`.
- **Swan conductor.** For every `v`, an element `m` of the local Galois module is fixed by
  `D.φ(G^v)` exactly when it is fixed by `D'.φ(G'^v)`, because the two images are equal. So the
  sets of fixed points, their cardinalities and the integrands of `torsionCompletionSwan` agree.

`#print axioms` for `torsionCompletionSwan_eq_of_datum` and
`torsionCompletionSwanDatumIndependence` lists only `propext`, `Classical.choice` and
`Quot.sound`.

## Sources

- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979): II §3,
  Theorem 1 and Corollary 4, pp. 30–31 (extension of valuations to a finite extension of a
  complete field; completions and decomposition groups); IV §3 (upper numbering).
