import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal

/-!
# Successive approximation by the adjoint action of a dynamic unipotent subgroup

Let `φ : H ⟶ G` be a homomorphism of affine groups over a field `k`, `χ` a cocharacter of `H`,
and write `𝔤(w)` for the weight spaces of `χ ≫ φ` in `Lie(G)(k)` and `𝔤(≥ n)` for
`weightAtLeast (χ ≫ φ) n`. Assume the first-order expansion of the adjoint action of the rational
points of `U_H(χ) = Dynamic.unipotent χ`, as in `AdjointUnipotentExpansionStatement`, and a
subspace `V` stable under `U_H(χ)(k)` whose filtration pieces have leading terms in `V`.

If `Y ∈ V ∩ 𝔤(2)` and `[dφ(𝔥(i)), Y]` contains `V ∩ 𝔤(i + 2)` for every `i ≥ 1`, then every
`X ∈ V` with `X - Y ∈ 𝔤(≥ 3)` is `Ad(φ u) Y` for a rational point `u` of `U_H(χ)`
(`exists_unipotent_smul_eq_of_bracket_surjective`). The proof removes the error term one weight at
a time and stops because `𝔤(≥ n) = 0` for large `n`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

namespace AdjointSuccessiveApproximation

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The weight space of weight `i` lies in `𝔤(≥ n)` when `n ≤ i`. -/
theorem weightSpace_le_weightAtLeast (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {n i : ℤ}
    (h : n ≤ i) :
    weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) i) ≤ weightAtLeast ν n :=
  le_iSup₂_of_le (f := fun (i : ℤ) (_ : n ≤ i) =>
    weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) i)) i h le_rfl

/-- The filtration `𝔤(≥ n)` decreases in `n`. -/
theorem weightAtLeast_le_of_le (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {m n : ℤ}
    (h : m ≤ n) : weightAtLeast ν n ≤ weightAtLeast ν m :=
  iSup₂_le fun _ hi => weightSpace_le_weightAtLeast ν (h.trans hi)

/-- In a finite-dimensional Lie algebra the filtration `𝔤(≥ n)` vanishes for large `n`: the weight
spaces of the characters `t ↦ t ^ i` are independent, so only finitely many are nonzero. -/
theorem exists_weightAtLeast_eq_bot [LocallyOfFiniteType G.X.hom]
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) : ∃ N : ℤ, weightAtLeast ν N = ⊥ := by
  classical
  let W : ℤ → Submodule k (Additive (lieKernel G k)) := fun i =>
    weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) i)
  have hind : iSupIndep W :=
    ((isInternal_weightSpace_of_isSplitTorus k G (Gm (Spec (CommRingCat.of k)))
      isSplitTorus_gm ν).submodule_iSupIndep).comp (Gm.powerHom_injective k)
  have hfin : {i : ℤ | W i ≠ ⊥}.Finite := by
    have := hind.fintypeNeBotOfFiniteDimensional
    exact Set.finite_coe_iff.mp (Finite.of_fintype {i // W i ≠ ⊥})
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, eq_bot_iff.mpr (iSup₂_le fun i hi => ?_)⟩
  by_contra hW
  have hne : W i ≠ ⊥ := fun h => hW h.le
  have := hB hne
  omega

/-- The adjoint action of a rational point is additive. -/
theorem smul_add_eq [LocallyOfFiniteType G.X.hom] (g : rationalPoints G)
    (a b : Additive (lieKernel G k)) : g • (a + b) = g • a + g • b :=
  map_add (RationalLie.conjugation G g) a b

/-- If `g • Y ≡ Y + ⁅x, Y⁆` modulo `𝔤(≥ w + j + 1)` for every `Y ∈ 𝔤(w)`, where `x` has weight
`j`, then `g • D - D ∈ 𝔤(≥ m + j)` for every `D ∈ 𝔤(≥ m)`. -/
theorem smul_sub_mem_weightAtLeast [LocallyOfFiniteType G.X.hom]
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (g : rationalPoints G)
    {j : ℤ} {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) j))
    (hg : ∀ w : ℤ, ∀ Y ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) w),
      g • Y - Y - ⁅x, Y⁆ ∈ weightAtLeast ν (w + j + 1))
    {m : ℤ} {D : Additive (lieKernel G k)} (hD : D ∈ weightAtLeast ν m) :
    g • D - D ∈ weightAtLeast ν (m + j) := by
  let f : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel G k) :=
    (RationalLie.conjugation G g).toLinearEquiv.toLinearMap - LinearMap.id
  have hf : ∀ y, f y = g • y - y := fun _ => rfl
  have hle : weightAtLeast ν m ≤ (weightAtLeast ν (m + j)).comap f := by
    refine iSup₂_le fun w hw Y hY => ?_
    rw [Submodule.mem_comap, hf]
    have h1 := weightAtLeast_le_of_le ν (show m + j ≤ w + j + 1 by omega) (hg w Y hY)
    have h2 : ⁅x, Y⁆ ∈ weightAtLeast ν (m + j) := by
      have h := Lie.lie_mem_weightSpace_add ν hx hY
      rw [← map_add (Gm.powerHom (Spec (CommRingCat.of k)))] at h
      exact weightSpace_le_weightAtLeast ν (show m + j ≤ j + w by omega) h
    have h3 := (weightAtLeast ν (m + j)).add_mem h1 h2
    rwa [sub_add_cancel] at h3
  have := hle hD
  rwa [Submodule.mem_comap, hf] at this

end AdjointSuccessiveApproximation

open AdjointSuccessiveApproximation

/-- **Successive approximation.** Let `φ : H ⟶ G` and `χ : 𝔾_m ⟶ H` be as in
`AdjointUnipotentExpansionStatement`, whose two conclusions are the hypotheses `hA1` and `hA2`.
Let `V ⊆ Lie(G)(k)` be a subspace stable under `Ad(φ u)` for `u ∈ U_H(χ)(k)` such that every
`v ∈ V ∩ 𝔤(≥ n)` has a leading term `r ∈ V ∩ 𝔤(n)` with `v - r ∈ 𝔤(≥ n + 1)`. Let `Y ∈ V` have
weight `2`, with `V ∩ 𝔤(i + 2) ⊆ ⁅dφ(𝔥(i)), Y⁆` for all `i ≥ 1`. Then every `X ∈ V` with
`X - Y ∈ 𝔤(≥ 3)` equals `Ad(φ u) Y` for some `u ∈ U_H(χ)(k)`. -/
theorem exists_unipotent_smul_eq_of_bracket_surjective
    {k : Type u} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (φ : H ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (hA1 : ∀ u ∈ (Dynamic.unipotent χ).rationalPoints, ∀ w : ℤ,
      ∀ Y ∈ weightSpace (χ ≫ φ) (Gm.powerHom (Spec (CommRingCat.of k)) w),
        rationalPoints.map φ u • Y - Y ∈ weightAtLeast (χ ≫ φ) (w + 1))
    (hA2 : ∀ j : ℤ, 1 ≤ j → ∀ z ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of k)) j),
      ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, ∀ w : ℤ,
        ∀ Y ∈ weightSpace (χ ≫ φ) (Gm.powerHom (Spec (CommRingCat.of k)) w),
          rationalPoints.map φ u • Y - Y - ⁅Lie.targetMapLinear φ k z, Y⁆ ∈
            weightAtLeast (χ ≫ φ) (w + j + 1))
    (V : Submodule k (Additive (lieKernel G k)))
    (hVad : ∀ u ∈ (Dynamic.unipotent χ).rationalPoints, ∀ v ∈ V,
      rationalPoints.map φ u • v ∈ V)
    (hVgr : ∀ n : ℤ, ∀ v ∈ V ⊓ weightAtLeast (χ ≫ φ) n,
      ∃ r ∈ V ⊓ weightSpace (χ ≫ φ) (Gm.powerHom (Spec (CommRingCat.of k)) n),
        v - r ∈ weightAtLeast (χ ≫ φ) (n + 1))
    {Y : Additive (lieKernel G k)}
    (hY : Y ∈ weightSpace (χ ≫ φ) (Gm.powerHom (Spec (CommRingCat.of k)) 2)) (hYV : Y ∈ V)
    (hsurj : ∀ i : ℤ, 1 ≤ i →
      ∀ r ∈ V ⊓ weightSpace (χ ≫ φ) (Gm.powerHom (Spec (CommRingCat.of k)) (i + 2)),
        ∃ z ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of k)) i),
          ⁅Lie.targetMapLinear φ k z, Y⁆ = r)
    {X : Additive (lieKernel G k)} (hXV : X ∈ V) (hX : X - Y ∈ weightAtLeast (χ ≫ φ) 3) :
    ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, rationalPoints.map φ u • Y = X := by
  -- the approximation to order `n + 3`
  have hstep : ∀ n : ℕ, ∃ u ∈ (Dynamic.unipotent χ).rationalPoints,
      X - rationalPoints.map φ u • Y ∈ weightAtLeast (χ ≫ φ) ((n : ℤ) + 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [map_one, one_smul]
      simpa using hX
    | succ n ih =>
      obtain ⟨u, hu, hXu⟩ := ih
      set Y' := rationalPoints.map φ u • Y with hY'def
      have hY'V : Y' ∈ V := hVad u hu Y hYV
      -- the leading term of the error
      obtain ⟨r, hr, hvr⟩ := hVgr ((n : ℤ) + 3) (X - Y')
        (Submodule.mem_inf.mpr ⟨V.sub_mem hXV hY'V, hXu⟩)
      have hi : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
      have hr' : r ∈ V ⊓ weightSpace (χ ≫ φ)
          (Gm.powerHom (Spec (CommRingCat.of k)) (((n : ℤ) + 1) + 2)) := by
        rwa [show ((n : ℤ) + 1) + 2 = (n : ℤ) + 3 by ring]
      obtain ⟨z, hz, hzY⟩ := hsurj ((n : ℤ) + 1) hi r hr'
      obtain ⟨u', hu', hexp⟩ := hA2 ((n : ℤ) + 1) hi z hz
      refine ⟨u' * u, Subgroup.mul_mem _ hu' hu, ?_⟩
      rw [map_mul, mul_smul, ← hY'def]
      set g := rationalPoints.map φ u'
      -- `Y' - Y ∈ 𝔤(≥ 3)` and `g` moves it only in weights `≥ n + 4`
      have hD : Y' - Y ∈ weightAtLeast (χ ≫ φ) 3 := by
        have h := hA1 u hu 2 Y hY
        rwa [← hY'def, show (2 : ℤ) + 1 = 3 by norm_num] at h
      have hdz := targetMapLinear_mem_weightSpace χ φ hz
      have hgD := smul_sub_mem_weightAtLeast (χ ≫ φ) g hdz hexp hD
      have hgY := hexp 2 Y hY
      have hlin : g • Y' = g • Y + g • (Y' - Y) := by
        rw [← smul_add_eq, show Y + (Y' - Y) = Y' by abel]
      have hsum : X - g • Y' =
          (X - Y' - r) - (g • Y - Y - ⁅Lie.targetMapLinear φ k z, Y⁆) -
            (g • (Y' - Y) - (Y' - Y)) := by
        rw [hlin, hzY]
        abel
      rw [hsum]
      have e1 : ((n + 1 : ℕ) : ℤ) + 3 = (n : ℤ) + 3 + 1 := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℤ) + 3 = 2 + ((n : ℤ) + 1) + 1 := by push_cast; ring
      have e3 : ((n + 1 : ℕ) : ℤ) + 3 = 3 + ((n : ℤ) + 1) := by push_cast; ring
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · rw [e1]; exact hvr
      · rw [e2]; exact hgY
      · rw [e3]; exact hgD
  obtain ⟨N, hN⟩ := exists_weightAtLeast_eq_bot (χ ≫ φ)
  obtain ⟨u, hu, hXu⟩ := hstep N.toNat
  refine ⟨u, hu, ?_⟩
  have h0 := weightAtLeast_le_of_le (χ ≫ φ) (show N ≤ (N.toNat : ℤ) + 3 by omega) hXu
  rw [hN, Submodule.mem_bot, sub_eq_zero] at h0
  exact h0.symm

end Langlands.Endoscopy.Weighted.GradedNilpotent
