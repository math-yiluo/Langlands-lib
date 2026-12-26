# Proof of the existence of Frobenius forms of geometric cyclic gradings

This module proves `Langlands.Endoscopy.Weighted.Facet.FrobeniusFormStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetFrobeniusDescent`):

```
theorem frobeniusForm : FrobeniusFormStatement
```

Every geometric cyclic grading `Γ` over a finite field `k` has a Frobenius form `Γ.Form`.

Notation: `kbar = AlgebraicClosure k`, `Frob = arithmeticFrobenius k`, `H = Γ.S.G` the split
group of the grading, and `ϑ` the pinned automorphism of `H_kbar` lifting `Γ.twist`.
`Γ.twistPoints x = ϑ (c x c⁻¹)`, with `c = Γ.conj`.

## Reduction

The module `Langlands.Endoscopy.Weighted.FacetFrobeniusFormLie` builds a form
`GeometricGrading.Form.ofFrobenius Γ G ψ h` from three pieces of data: an affine group `G`
over `k`, an isomorphism `ψ : G_kbar ≅ H_kbar`, and the `frobenius` clause of `Form`. That
module also proves the reductivity, rank and Lie clauses. This module provides the data:

- `GeometricGrading.FrobeniusClause Γ ψ` is the `frobenius` field of `Form`.
- `GeometricGrading.exists_frobeniusIso Γ`: there are `G`, affine over `k`, and `ψ` with
  `Γ.FrobeniusClause ψ`. In words, `ψ ∘ Frob_G = Γ.twistPoints ∘ Frob ∘ ψ` on `kbar`-points.

`frobeniusForm` combines the two.

## The twisted Frobenius has finite period

Points of `H` with values in `kbar` form a group `P`. `frobAut H ∈ MulAut P` is the action of
`Frob`. `twistMul ∈ MulAut P` is `x ↦ ϑ (c x c⁻¹)`, and `twistMul_apply` identifies it with
`Γ.twistPoints`. Its action on points is `levelPoints` (see
`Langlands.Endoscopy.Weighted.FacetFrobeniusPoints`).

- `frobAut_conj`: `Frob ∘ ϑ ∘ Frob⁻¹ = ϑ ∘ Ad(z)` on `P` for some point `z`. The torus of the
  split chart is split and defined over `k`, so `Frob` acts trivially on its root datum
  (`Γ.S.split`). By `GaloisPinningData.exists_descentConjugate_basedRootDatumAutLift`, the
  Galois conjugate of `ϑ` is `Ad(z₀) ≫ ϑ`. `levelPoints_descentConjugate` and
  `levelPoints_innerIso` translate this to points.
- `exists_twist_period`: `(twistMul * frobAut H) ^ n = frobAut H ^ n` for some `n > 0`. This is
  `TwistPeriod.exists_pow_eq_pow`. Its inputs are `frobAut_conj` and the finite order of `ϑ`,
  which is the image of the finite-order element `Γ.twist`. They also include the
  Frobenius-periodicity of points and the finiteness of their fixed sets
  (`exists_frobenius_pow_smul_eq`, `finite_setOf_frobenius_pow_smul_eq`).

## A finite level

- `exists_level_twist`: some finite intermediate field `E ⊆ kbar` carries an automorphism of
  `H_E` that acts on points as `twistMul`. It is a finite model
  (`Descent.FiniteStage.nonempty_isoModel`) of `φ = innerIso c₀ ≪≫ ϑ`, where
  `pointValue c₀ = c`. `levelPoints_isoModel` compares the points.
- `exists_intermediateField_finrank` gives an intermediate field `K` of degree
  `n · [E : k]`, the image of `FiniteField.Extension` under `IsAlgClosed.lift`.
  `le_of_finrank_dvd` shows `E ≤ K`: an element `r ∈ E` satisfies `r ^ (q ^ [K:k]) = r`, and
  `mem_of_frobenius_pow` says that such elements lie in `K`, by counting roots. Then
  `exists_levelPoints_of_le` moves the automorphism to `K`.
- `levelFrobenius K` is the Frobenius of `K`, and it generates `Gal(K/k)`. Its powers are
  restrictions of powers of `Frob` (`levelFrobenius_pow_apply`), and its order is `[K : k]`.

## Descent

`exists_frobeniusIso_of_level` works with a field `K` of finite degree over `k`, with
`k → K → kbar`. It assumes that `n` divides `[K : k]` and that `α ∈ Aut H_K` acts on points as
`twistMul`.

1. Write `γ = levelFrobenius K`. In `Aut H_K ⋊ Gal(K/k)` the first component of `(α, γ) ^ m`
   acts on points as `(twistMul * frobAut) ^ m * (frobAut ^ m)⁻¹`
   (`levelPointsAut_semidirect_pow`). The induction step uses `semidirect_pow_succ_left` and
   `levelPointsAut_galoisAutAction`; the latter computes the conjugate of `α` with
   `levelPoints_descentConjugate`.
2. For `m = [K : k]` this is trivial on points, since `n ∣ m`. Hence the first component is
   trivial (`levelPointsAut_eq_one`, which uses `levelPoints_injective` and the reducedness of
   the smooth group `H_K`). The second component is `γ ^ [K:k] = 1`. So the order of `(α, γ)`
   divides that of `γ`.
3. `exists_twistedForm` gives an affine `G` over `k` and `s : G_K ≅ H_K` with
   `descentConjugate γ s ≫ α = s`. `exists_levelPoints_extend` extends `s` to
   `ψ : G_kbar ≅ H_kbar` with the same action on points.
4. On points, `levelPoints_descentConjugate` turns this relation into
   `s(y) = twistMul (Frob • s (Frob⁻¹ • y))`. Taking `y = Frob • x` gives the `frobenius`
   clause.

`exists_frobeniusIso` assembles the period, the finite level and the descent.
