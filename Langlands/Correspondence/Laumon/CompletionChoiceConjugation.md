# Conjugate completion choices at a point

Module `Langlands.Correspondence.Laumon.CompletionChoiceConjugation`, namespace
`Langlands.Henniart.Laumon`. Let `C` be an integral scheme, `K = K(C)` its function field and `z`
a point of `C`. A completion choice at `z` (`PointCompletionChoice C z`, from
`Langlands.Correspondence.Laumon.EulerPoincare`) consists of an affine open `W ∋ z`, a maximal
ideal `Q` of the integral closure `B_W` of `Γ(C, W)` in `K^sep` above the prime of `z`, and a
completion datum at `Q`. The module shows the following. If `Γ(C, W)` is a Dedekind domain in
which the prime of `z` is nonzero, the valuations of `K^sep` defined by two completion choices
at `z` differ by an element `τ` of `Gal(K^sep/K)`. Moving the first datum along `τ`
(`PlaceCompletionDatum.transport` in `CompletionSwanTransport`) gives a datum at the place of
the second choice with the same Swan conductor.

Mathematically this is the conjugacy of the places above a point: at each finite Galois level by
J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, I §7, Proposition 19, and in the profinite
limit by compactness. A valuation of `K^sep` that is at most one on `B_W` is determined by its
centre on `B_W`, because `B_W` is integrally closed with Dedekind base.

## Valuations with a given centre

- `valuation_lt_one_iff_of_le_one_iff`: two valuations of a field with the same elements of
  value at most one have the same elements of value less than one (they are equivalent,
  `Valuation.isEquiv_iff_val_le_one`).
- `mem_stabilizer_of_valuation_le_one_iff`: let `v` be a valuation of `Ω` that is at most one on
  the integral closure `B` of `R` and less than one exactly on the ideal `Q` of `B`. An
  automorphism `g` of `Ω` over `K` preserving the valuation ring of `v` then lies in the
  stabilizer of `Q`: `b ∈ g • Q` iff `v(g⁻¹ b) < 1` iff `v(b) < 1`, by the previous lemma
  applied to `v ∘ g`.
- `exists_algEquiv_valuation_le_one_iff`: let `Ω` be a separable closure of `K`. Let `v` be a
  valuation of `Ω` at most one on `B` with centre `Q`, and `v'` a valuation of `Ω` at most one
  on `R` whose centre on `R` is `Q ∩ R`, containing a nonzero element. Then for some
  `τ ∈ Gal(Ω/K)` the valuation rings of `v ∘ τ⁻¹` and `v'` coincide.

  Proof. Elements of `B` are integral over the valuation ring of `v'`, so `v' ≤ 1` on `B`. Its
  centre `P` on `B` is a prime with `P ∩ R = Q ∩ R`. With the discrete topology on `B`,
  `Gal(Ω/K)` acts continuously, because stabilizers of integral elements are open
  (`stabilizer_isOpen_of_isIntegral`). The invariants of `B` are `R`, because `K` is the fixed
  field and `R` is integrally closed. Mathlib's profinite transitivity
  (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) gives `τ` with `P = τ • Q`. Then
  `v ∘ τ⁻¹` has centre `P` on `B`. Two valuations at most one on `B` with the same centre,
  containing a nonzero element of the Dedekind domain `R`, are equivalent
  (`valuation_isEquiv_of_integral_center` in `PlaceCompletionDatumComparison`).

## Comparing charts

- `exists_mul_eq_and_mem_iff_of_isLocalization`: let a local ring `S` be the localization of
  `A` at `p` and of `A'` at `p'`, compatibly with maps to a field `L`. Then every `a ∈ A`
  equals `a'/s'` in `L` with `a', s' ∈ A'` and `s' ∉ p'`, and `a ∈ p` iff `a' ∈ p'`. This
  follows from `IsLocalization.surj` and `IsLocalization.AtPrime.to_map_mem_maximal_iff`.

## Completion data

- `PlaceCompletionDatum.sepValuation` (a definition), with `PlaceCompletionDatum.valuation_apply`:
  the valuation of `K^sep` induced by a completion datum `D`. It is the valuation of the
  separable closure of `κ((t))` (`closureValuation`) pulled back along `D.ι`.
- `PlaceCompletionDatum.valuation_apply_of_mem_stabilizer`: this valuation is invariant under
  the stabilizer of `Q`. Such an element lies in `Gal(K^sep/K_Q)`, where it is `φ(σ)` for some
  `σ`, and `ι ∘ φ(σ) = σ ∘ ι`. The valuation of `κ((t))^sep` is Galois invariant
  (`closureValuation_algEquiv_apply`).
- `PlaceCompletionDatum.mem_stabilizer_iff`: the stabilizer of `Q` is the set of automorphisms
  preserving the valuation ring of `D`. One direction is the previous lemma, the other
  `mem_stabilizer_of_valuation_le_one_iff`.
- `placeDecompositionField_iff_of_valuation`: if `τ` carries the valuation ring of a datum `D`
  at `Q` onto that of a datum `D'` at `Q'`, then `τ` carries the decomposition field of `Q` onto
  that of `Q'`. By the previous lemma, conjugation by `τ` carries the stabilizer of `Q` onto
  that of `Q'`, and the decomposition fields are their fixed fields.
- `integral_of_valuation_le_one_iff`: under the same hypothesis, `v ∘ D.ι ∘ τ⁻¹` is at most
  one on `B_{W'}` and less than one exactly on `Q'`. This is the integrality clause of a datum
  at `Q'` and is read off from `D'` with `valuation_lt_one_iff_of_le_one_iff`.

## Completion choices

- `PointCompletionChoice.valuation_algebraMap`: for completion choices `c` and `c'` at `z`, the
  valuation of `c'` is at most one on `Γ(C, c.W)`, with centre the prime of `z` there. Both
  `Γ(C, c.W)` and `Γ(C, c'.W)` localize to the local ring of `C` at `z`
  (`IsAffineOpen.isLocalization_stalk`), compatibly with the maps to `K`
  (`functionField_isScalarTower`). By the previous section every `a ∈ Γ(C, c.W)` is `a'/s'`
  with `s'` outside the prime of `z` in `Γ(C, c'.W)`. That prime is the centre of the valuation
  of `c'` on `Γ(C, c'.W)`, so the valuation of `s'` is one.
- `PointCompletionChoice.exists_conj`: if `Γ(C, c.W)` is a Dedekind domain and the prime of `z`
  in it is nonzero, some `τ ∈ Gal(K^sep/K)` carries the valuation ring of `c` onto that of `c'`.
  This is `exists_algEquiv_valuation_le_one_iff` with `v` the valuation of `c` and `v'` that
  of `c'`, by the previous lemma. `K` is the fraction field of `Γ(C, c.W)`
  (`functionField_isFractionRing_of_isAffineOpen`).
- `PointCompletionChoice.exists_datum_completionSwan_eq`: under the same hypotheses, assume
  the local monodromies of a lisse sheaf `F` at the places of `c` and `c'` are the restrictions
  of its generic monodromy. Then some completion datum at the place of `c'` has the same
  `completionSwan` as the datum of `c`. Take `τ` from `exists_conj`. Transport the datum of `c`
  along `τ` (`placeDecompositionField_iff_of_valuation` and `integral_of_valuation_le_one_iff`
  give the hypotheses of `PlaceCompletionDatum.transport`), and apply
  `completionSwan_transport`.
