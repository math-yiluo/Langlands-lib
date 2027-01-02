import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.GroupScheme.Rational.RelativeCharacterRootComplementProof
import Langlands.GroupScheme.Rational.RankOneCharacterComparison
import Langlands.GroupScheme.Rational.SpanAnnihilatingCocharacter
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Langlands.Geometry.Building.CocharacterUniformizerProof

/-! # Fixed characters and a geometric norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.LinearAlgebra.RationalSpan
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.NormCharacter

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer

variable {K : Type} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  {T V : CommGroupScheme (Spec (CommRingCat.of K))}

private theorem multiple_restrict (i : T.toGrp ⟶ G) (ht : IsSplitTorus T.toGrp)
    (χ : characterLattice T) (h : toRat χ ∈ (rationalCharacterRestrictRat i).range) :
    ∃ d : ℕ, 0 < d ∧ ∃ ψ : rationalCharacters G, d • χ = torusCharacterRestrict i ψ := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨d, hd, ψ, he⟩ := exists_pos_nsmul_eq_toRat y
  refine ⟨d, hd, ψ, ht.character_toRat_injective ?_⟩
  rw [map_nsmul, ← hy, ← map_nsmul, he]
  rfl

private theorem eq_one (ht : IsSplitTorus T.toGrp) (x : rationalPoints T.toGrp)
    (h : ∀ ψ : rationalCharacters T.toGrp, rationalCharacterEval ψ x = 1) : x = 1 := by
  apply (characterLattice.pointCharactersEquiv T ht _).injective
  rw [map_one]
  apply MonoidHom.ext
  intro χ
  apply Units.map_injective (f := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom)
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  rw [MonoidHom.one_apply, map_one]
  exact h ((rationalCharacters.equivCharacterLattice T).symm χ.toAdd)

/-- A character trivial on a split torus map's point kernel factors through
that map after taking a positive multiple. -/
theorem torus_power [Infinite K] (f : T.toGrp ⟶ V.toGrp)
    (ht : IsSplitTorus T.toGrp) (hv : IsSplitTorus V.toGrp)
    (χ : rationalCharacters T.toGrp)
    (hk : ∀ t, rationalPoints.map f t = 1 → rationalCharacterEval χ t = 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ ψ : rationalCharacters V.toGrp, d • χ = characterRestrict f ψ := by
  let a := rationalCharacters.equivCharacterLattice T χ
  let W := (rationalCharacterRestrictRat f).range
  obtain ⟨ν, hν, test⟩ := ht.exists_cocharacter_zero_iff_mem_subspace W {a}
    (Set.finite_singleton _)
  have ha : toRat a ∈ W := by
    apply (test a rfl).mp
    apply splitTorus.eq_zero_of_forall_units_zpow_eq_one (k := K)
    intro b
    rw [← CocharacterUniformizer.rationalCharacterEval_cocharacterPoints]
    unfold a
    rw [AddEquiv.symm_apply_apply]
    apply hk
    apply eq_one hv
    intro ψ
    rw [rationalCharacterEval_map_cocharacterPoints,
      hν (torusCharacterRestrict f ψ) ⟨toRat ψ, rfl⟩, zpow_zero]
  obtain ⟨d, hd, ψ, he⟩ := multiple_restrict f ht a ha
  refine ⟨d, hd, ψ, (rationalCharacters.equivCharacterLattice T).injective ?_⟩
  rw [map_nsmul]
  exact he

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A Weyl-fixed character of a maximal split torus extends to the ambient
group after taking a positive multiple. -/
theorem ambient_power (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (χ : characterLattice T)
    (h : letI := hi.isSplitSubtorus.mono
         ∀ n : normalizerPoints i, weylAction i n χ = χ) :
    ∃ d : ℕ, 0 < d ∧ ∃ ψ : rationalCharacters G, d • χ = torusCharacterRestrict i ψ := by
  let _ := hi.isSplitSubtorus.mono
  let _ : Finite (relativeWeylGroup i) := hG.finite_relativeWeylGroup i hi
  let _ : Fintype (relativeWeylGroup i) := Fintype.ofFinite _
  apply multiple_restrict i hi.1.1
  have hm : toRat χ ∈ relativeRootSpan i ⊔ (rationalCharacterRestrictRat i).range := by
    rw [hG.relativeRootSpan_sup_restrictionRange_eq_top i hi]
    exact Submodule.mem_top
  obtain ⟨x, hx, _, ⟨y, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
  have hz : x = 0 := by
    apply Langlands.LinearAlgebra.eq_zero_of_fixed_of_mem_span_negated
      (relativeWeylFullRatAction i) (R := toRat '' relativeRoots i) _ hx
    · intro w
      apply add_right_cancel (b := rationalCharacterRestrictRat i y)
      rw [← relativeWeylFullRatAction_restrictionRange i w y, ← map_add,
        relativeWeylFullRatAction_restrictionRange i w y, he]
      induction w using QuotientGroup.induction_on with
      | _ n => rw [relativeWeylFullRatAction_mk, ratAut_toRat, h]
    · rintro _ ⟨α, hα, rfl⟩
      obtain ⟨n, hn⟩ := hG.exists_weylAction_eq_neg i hi α hα
      exact ⟨QuotientGroup.mk n, by rw [relativeWeylFullRatAction_mk, ratAut_toRat, hn, map_neg]⟩
  rw [hz, zero_add] at he
  exact ⟨y, he⟩

private theorem charEval_injective [Infinite K] (P : SplitPinning G) :
    Function.Injective P.charEval := by
  let _ := CocharacterUniformizer.latticePairing_isPerfPair K P.torus P.isSplitTorus
  intro a b e
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing P.torus)).injective
  apply LinearMap.ext
  intro ν
  apply sub_eq_zero.mp
  apply splitTorus.eq_zero_of_forall_units_zpow_eq_one (k := K)
  intro t
  rw [zpow_sub, ← P.charEval_torusCocharacterPoint, ← P.charEval_torusCocharacterPoint, e,
    mul_inv_cancel]

private theorem eval_nsmul {J : GroupScheme (Spec (CommRingCat.of K))}
    (n : ℕ) (χ : rationalCharacters J) (x : rationalPoints J) :
    rationalCharacterEval (n • χ) x = rationalCharacterEval χ x ^ n := by
  induction n with
  | zero => rw [zero_smul, rationalCharacterEval_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, rationalCharacterEval_add, ih, pow_succ]

variable {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

/-- A positive power of a character on the source agreeing with an ambient
target character along the linear part of the norm chart. -/
structure MatchingPower (χ : rationalCharacters G) where
  d : ℕ
  pos : 0 < d
  ψ : rationalCharacters H
  eval : ∀ t, rationalCharacterEval χ (N.sourceT t) ^ d =
    rationalCharacterEval ψ (N.targetT (N.ξPoints t))

open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

private theorem target_conj (y z : rationalPoints H) :
    (rationalTwist θ).conj y (z * N.e') = y⁻¹ * z * y * N.e' := by
  rw [conj_at_origin, N.central, Iso.refl_hom, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id]

omit [IsAffineHom G.X.hom] in
private theorem fixed_conj (χ : rationalCharacters G)
    (hχ : characterRestrict α.hom χ = χ) (x p : rationalPoints G) :
    rationalCharacterEval χ ((rationalTwist α).conj x p) = rationalCharacterEval χ p := by
  change rationalCharacterEval χ (x⁻¹ * p * rationalPoints.map α.hom x) = _
  rw [map_mul, map_mul, map_inv, ← rationalCharacterEval_characterRestrict, hχ]
  rw [mul_comm _ (rationalCharacterEval χ x), ← mul_assoc, mul_inv_cancel, one_mul]

variable [CharZero K] [IsAlgClosed K]

private theorem source_eq (hw : N.WeylCompatibility)
    (χ : rationalCharacters G) (hχ : characterRestrict α.hom χ = χ)
    (t s : rationalPoints N.P.torus.toGrp) (y : rationalPoints H)
    (hy : y⁻¹ * N.targetT (N.ξPoints t) * y = N.targetT (N.ξPoints s)) :
    rationalCharacterEval χ (N.sourceT t) = rationalCharacterEval χ (N.sourceT s) := by
  have h₁ : N.Related (N.targetT (N.ξPoints s) * N.e') (N.sourceT t * N.e) :=
    ⟨t, 1, y, by rw [conj_at_origin, map_one, inv_one, one_mul, mul_one],
      by rw [target_conj, hy]⟩
  have h₂ : N.Related (N.targetT (N.ξPoints s) * N.e') (N.sourceT s * N.e) :=
    ⟨s, 1, 1, by rw [conj_at_origin, map_one, inv_one, one_mul, mul_one],
      by rw [target_conj, inv_one, one_mul, mul_one]⟩
  obtain ⟨x, hx⟩ := normClass G H α θ N hw _ _ _ h₁ h₂
  have e := congrArg (rationalCharacterEval χ) hx
  rw [fixed_conj χ hχ, map_mul, map_mul] at e
  exact mul_right_cancel e

private theorem weyl_fixed (hw : N.WeylCompatibility)
    (χ : rationalCharacters G) (hχ : characterRestrict α.hom χ = χ)
    (d : ℕ) (v : characterLattice N.Q.torus)
    (hv : ∀ t, rationalCharacterEval χ (N.sourceT t) ^ d = N.Q.charEval v (N.ξPoints t)) :
    letI := N.Q.isMaximalTorus.2.1.mono
    ∀ n : normalizerPoints N.Q.inclusion, weylAction N.Q.inclusion n v = v := by
  let _ := N.Q.isMaximalTorus.2.1.mono
  intro n
  have he : (normalizingAut N.Q.inclusion n).hom ≫ v = v := by
    apply charEval_injective N.Q
    apply MonoidHom.ext
    intro u
    obtain ⟨t, rfl⟩ := N.onto u
    rw [← N.Q.charEval_map]
    obtain ⟨s, hs⟩ := N.onto (rationalPoints.map
      (CommGroupScheme.groupHom (normalizingAut N.Q.inclusion n).hom) (N.ξPoints t))
    rw [← hs, ← hv, ← hv, source_eq N hw χ hχ t s (n.val⁻¹)]
    rw [inv_inv, hs]
    exact N.Q.conj_map_inclusion n _
  rw [weylAction_apply]
  exact (congrArg ((normalizingAut N.Q.inclusion n).inv ≫ ·) he).symm.trans
    (Iso.inv_hom_id_assoc _ _)

/-- Fixed characters descend through the norm and extend to the target
after a positive multiple, under Weyl compatibility. -/
theorem matching_power (hw : N.WeylCompatibility)
    (χ : rationalCharacters G) (hχ : characterRestrict α.hom χ = χ) :
    Nonempty (MatchingPower N χ) := by
  have hk : ∀ t, N.ξPoints t = 1 →
      rationalCharacterEval (characterRestrict N.P.inclusion χ) t = 1 := by
    intro t ht
    rw [rationalCharacterEval_characterRestrict]
    exact (source_eq N hw χ hχ t 1 1 (by simp only [ht, map_one, inv_one, mul_one])).trans
      (by rw [map_one, map_one])
  obtain ⟨d, hd, v, hv⟩ := torus_power (CommGroupScheme.groupHom N.ξ)
    N.P.isSplitTorus N.Q.isSplitTorus (characterRestrict N.P.inclusion χ) hk
  let w := rationalCharacters.equivCharacterLattice N.Q.torus v
  have he : ∀ t, rationalCharacterEval χ (N.sourceT t) ^ d =
      N.Q.charEval w (N.ξPoints t) := by
    intro t
    rw [NormChart.sourceT, ← rationalCharacterEval_characterRestrict, ← eval_nsmul, hv,
      rationalCharacterEval_characterRestrict]
    rfl
  obtain ⟨m, hm, ψ, hψ⟩ := ambient_power N.Q.isConnectedReductive N.Q.inclusion
    (N.Q.isMaximalTorus.isMaximalSplitTorus N.Q.isSplitTorus) w (weyl_fixed N hw χ hχ d w he)
  refine ⟨d * m, Nat.mul_pos hd hm, ψ, fun t => ?_⟩
  rw [pow_mul, he, NormChart.targetT, ← rationalCharacterEval_characterRestrict]
  change rationalCharacterEval v (N.ξPoints t) ^ m = _
  rw [← eval_nsmul]
  exact congrArg (fun c => rationalCharacterEval c (N.ξPoints t)) hψ

omit [CharZero K] [IsAlgClosed K] in
theorem MatchingPower.relative {χ : rationalCharacters G}
    (p : MatchingPower N χ) (hχ : characterRestrict α.hom χ = χ)
    {δ : rationalPoints H} {g : rationalPoints G} (h : N.Related δ g) :
    (rationalCharacterEval χ g / rationalCharacterEval χ N.e) ^ p.d =
      rationalCharacterEval p.ψ δ / rationalCharacterEval p.ψ N.e' := by
  obtain ⟨t, x, y, rfl, rfl⟩ := h
  rw [fixed_conj χ hχ, map_mul, mul_div_cancel_right, p.eval, target_conj, map_mul,
    mul_div_cancel_right, map_mul, map_mul, map_inv,
    mul_comm _ (rationalCharacterEval p.ψ y), ← mul_assoc, mul_inv_cancel, one_mul]

omit [CharZero K] [IsAlgClosed K] in
/-- On two related pairs the chart origins cancel. The resulting character
identity is on ratios of actual points. -/
theorem MatchingPower.ratio {χ : rationalCharacters G}
    (p : MatchingPower N χ) (hχ : characterRestrict α.hom χ = χ)
    {δ₁ δ₂ : rationalPoints H} {γ₁ γ₂ : rationalPoints G}
    (h₁ : N.Related δ₁ γ₁) (h₂ : N.Related δ₂ γ₂) :
    rationalCharacterEval χ (γ₁ * γ₂⁻¹) ^ p.d =
      rationalCharacterEval p.ψ (δ₁ * δ₂⁻¹) := by
  have e := congrArg₂ (· / ·) (p.relative N hχ h₁) (p.relative N hχ h₂)
  rw [← div_pow, div_div_div_cancel_right, div_div_div_cancel_right] at e
  simpa only [map_mul, map_inv, div_eq_mul_inv] using e

end Langlands.Stabilization.Geometric.NormCharacter
