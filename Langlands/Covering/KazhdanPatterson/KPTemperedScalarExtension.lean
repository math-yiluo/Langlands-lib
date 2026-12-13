import Langlands.Covering.KazhdanPatterson.KPTemperedCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Representation.CommutatorTwistModel

/-! # Extending a metic scalar character to the center of the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap sectionMap_mul inl_injective
  inl_mul_sectionMap projection_inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n r : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hd : ∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hd hA in
/-- The cocycle is trivial on pairs of scalar `n`th powers. -/
theorem kp_scalarPowerLift_mul (x y : Fˣ) :
    scalarPowerLift G n (x * y) = scalarPowerLift G n x * scalarPowerLift G n y := by
  have h : G (scalar (x ^ n), scalar (y ^ n)) = 1 := by
    rw [← diagonalUnits_const_eq_scalar, ← diagonalUnits_const_eq_scalar, hd, torusPairing_apply]
    simp only [Finset.prod_const_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_pow, MonoidHom.pow_apply, hA, one_pow, one_zpow, mul_one]
  unfold scalarPowerLift
  rw [sectionMap_mul, h, map_one, one_mul, mul_pow, map_mul]

include hd hA in
/-- The character on `Fˣ` obtained from the scalar powers in the center. -/
def kpScalarPowerCharacter (ωt : Subgroup.center G.Extension →* ℂˣ) : Fˣ →* ℂˣ where
  toFun x := ωt ⟨_, scalarPowerLift_mem_center G n hA x⟩
  map_one' := by
    convert map_one ωt using 2
    apply Subtype.ext
    change sectionMap G (scalar ((1 : Fˣ) ^ n)) = 1
    rw [one_pow, map_one]
    rfl
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg ωt (Subtype.ext (kp_scalarPowerLift_mul G hA hd x y))

include hd hA in
theorem kpScalarPowerCharacter_roots (ωt : Subgroup.center G.Extension →* ℂˣ)
    (ζ : rootsOfUnity n F) : kpScalarPowerCharacter G hA hd ωt ζ = 1 := by
  change ωt ⟨_, scalarPowerLift_mem_center G n hA ζ⟩ = 1
  convert map_one ωt using 2
  apply Subtype.ext
  change sectionMap G (scalar ((ζ : Fˣ) ^ n)) = 1
  rw [show (ζ : Fˣ) ^ n = 1 from ζ.property, map_one]
  rfl

private theorem exists_char_over_map {A B : Type} [Group A] [Group B]
    (hcomm : ∀ a b : B, a * b = b * a) (f : A →* B) (χ : A →* ℂˣ)
    (h : f.ker ≤ χ.ker) : ∃ ψ : B →* ℂˣ, ∀ x, ψ (f x) = χ x := by
  have hk : f.rangeRestrict.ker ≤ χ.ker := by
    intro x hx
    exact h (show f x = 1 from congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  let θ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, hk⟩
  have he (x : A) : θ (f.rangeRestrict x) = χ x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hc (x y : B) : x * y * x⁻¹ * y⁻¹ ∈ (⊥ : Subgroup B) := by
    rw [hcomm x y, mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨ψ, hp, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) ⊥ f.range hc θ
    (fun z hz => by rw [show z = 1 from Subtype.ext (Subgroup.mem_bot.mp hz), map_one])
  exact ⟨ψ, fun x => (hp (f.rangeRestrict x)).trans (he x)⟩

include hd hA in
/-- A unitary scalar character trivial on `μₙ` extends with prescribed genuineness. -/
theorem exists_kp_unitary_center_extension [NeZero n] (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ)
    (hu : ∀ x, ‖(ω x : ℂ)‖ = 1) (hm : ∀ ζ : rootsOfUnity n F, ω ζ = 1) :
    ∃ ωt : Subgroup.center G.Extension →* ℂˣ,
      (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) ∧
      (∀ x, ωt ⟨_, scalarPowerLift_mem_center G n hA x⟩ = ω x) ∧
      ∀ z, ‖(ωt z : ℂ)‖ = 1 := by
  let Z := Subgroup.center G.Extension
  have hcomm (a b : Z) : a * b = b * a := Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val)
  let f : (rootsOfUnity n F × Fˣ) →* Z := {
    toFun p := ⟨inl G p.1 * scalarPowerLift G n p.2,
      Z.mul_mem (G.inl_mem_center _) (scalarPowerLift_mem_center G n hA _)⟩
    map_one' := by
      apply Subtype.ext
      change inl G 1 * sectionMap G (scalar ((1 : Fˣ) ^ n)) = 1
      rw [map_one, one_mul, one_pow, map_one]
      rfl
    map_mul' := by
      rintro ⟨a,x⟩ ⟨b,y⟩
      apply Subtype.ext
      change inl G (a * b) * scalarPowerLift G n (x * y) =
        inl G a * scalarPowerLift G n x * (inl G b * scalarPowerLift G n y)
      rw [map_mul, kp_scalarPowerLift_mul G hA hd, mul_assoc, mul_assoc, ← mul_assoc (inl G b),
        ← Subgroup.mem_center_iff.mp (G.inl_mem_center b) (scalarPowerLift G n x), mul_assoc] }
  let χ := ε.val.coprod ω
  have hk : f.ker ≤ χ.ker := by
    rintro ⟨a,x⟩ hx
    have he : inl G a * scalarPowerLift G n x = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hp := congrArg (projection G) he
    rw [map_mul, projection_inl, one_mul, projection_scalarPowerLift, map_one] at hp
    have hx' : x ^ n = 1 := (GeneralLinear.scalarEmbedding (R := F) hr).injective
      (hp.trans (map_one scalar).symm)
    unfold scalarPowerLift at he
    rw [hx', map_one, show sectionMap G 1 = 1 from rfl, mul_one] at he
    have ha := inl_injective G (he.trans (map_one _).symm)
    change ε.val a * ω x = 1
    rw [ha, map_one, one_mul]
    exact hm ⟨x, hx'⟩
  obtain ⟨ωt, ht⟩ := exists_char_over_map hcomm f χ hk
  refine ⟨ωt, ?_, ?_, ?_⟩
  · intro a
    have he : f (a,1) = ⟨inl G a, G.inl_mem_center a⟩ := by
      apply Subtype.ext
      change inl G a * sectionMap G (scalar ((1 : Fˣ) ^ n)) = inl G a
      rw [one_pow, map_one, show sectionMap G 1 = 1 from rfl, mul_one]
    rw [← he, ht]
    exact (show ε.val a * ω 1 = ε.val a by rw [map_one, mul_one])
  · intro x
    have he : f (1,x) = ⟨_, scalarPowerLift_mem_center G n hA x⟩ := by
      apply Subtype.ext
      change inl G 1 * scalarPowerLift G n x = scalarPowerLift G n x
      rw [map_one, one_mul]
    rw [← he, ht]
    exact (show ε.val 1 * ω x = ω x by rw [map_one, one_mul])
  · intro z
    have hp := G.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hp
    obtain ⟨x, hx⟩ := hp
    let a := (z.val ^ n).left
    have he : f (a,x) = z ^ n := by
      apply Subtype.ext
      change inl G a * sectionMap G (scalar (x ^ n)) = z.val ^ n
      rw [map_pow, show scalar x = projection G z.val from hx, ← map_pow]
      exact inl_mul_sectionMap G _
    have ha : ‖(ε.val a : ℂ)‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hA, map_one, Units.val_one,
        norm_one, one_pow]
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← he, ht, one_pow]
    change ‖(ε.val a : ℂ) * (ω x : ℂ)‖ = 1
    rw [norm_mul, ha, hu, one_mul]

end Langlands.KazhdanPatterson
