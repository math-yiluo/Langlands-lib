import Langlands.Covering.KazhdanPatterson.KPSegmentInducingData
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Group.GL.DeterminantNormDegree
import Langlands.Representation.CommutatorTwistModel

/-! # Restriction and extension of central characters along scalar powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_inl sectionMap
  sectionMap_mul)

attribute [local instance] trivialCoefficientAction

/-- A character trivial on the kernel of a homomorphism to a commutative group factors
through a character of the whole target, by divisibility of the complex units. -/
theorem exists_complexCharacter_of_ker_le {A B : Type*} [Group A] [CommGroup B]
    (f : A →* B) (χ : A →* ℂˣ) (h : f.ker ≤ χ.ker) :
    ∃ ω : B →* ℂˣ, ∀ a, ω (f a) = χ a := by
  obtain ⟨g, hg⟩ := f.rangeRestrict_surjective.hasRightInverse
  have hk : f.rangeRestrict.ker ≤ χ.ker := fun _ ha => h (congrArg Subtype.val ha)
  let ν := f.rangeRestrict.liftOfRightInverseAux g hg χ hk
  obtain ⟨ω, hω, _⟩ := CommutatorTwistModel.exists_extend_character (⊥ : Subgroup B) f.range
    (fun x y => by rw [Subgroup.mem_bot, mul_comm x y, mul_inv_cancel_right, mul_inv_cancel])
    ν (fun x hx => by rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp hx), map_one])
  refine ⟨ω, fun a => (hω (f.rangeRestrict a)).trans ?_⟩
  exact MonoidHom.liftOfRightInverseAux_comp_apply _ _ hg χ hk a

variable {F : Type*} [Field F] {r n : ℕ} (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hG : ∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The normalized section sends a scalar power with trivial entry to the identity. -/
theorem scalarPowerLift_eq_one {z : Fˣ} (hz : z ^ n = 1) : scalarPowerLift G n z = 1 := by
  rw [scalarPowerLift, hz, map_one]
  rfl

include hG in
/-- The section on scalar powers defines a homomorphism to the center. -/
theorem exists_kpScalarPowerHom :
    ∃ p : Fˣ →* Subgroup.center G.Extension, ∀ z,
      p z = ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ := by
  refine ⟨{ toFun := fun z => ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩
            map_one' := Subtype.ext (scalarPowerLift_eq_one G (one_pow n))
            map_mul' := ?_ }, fun z => rfl⟩
  intro x y
  apply Subtype.ext
  change sectionMap G (scalar ((x * y) ^ n)) =
    sectionMap G (scalar (x ^ n)) * sectionMap G (scalar (y ^ n))
  have he : G (scalar (x ^ n), scalar (y ^ n)) = 1 := by
    rw [← diagonalUnits_const_eq_scalar, ← diagonalUnits_const_eq_scalar, hG]
    change torusPairing H c ((fun _ : Fin r => x) ^ n) _ = 1
    rw [map_pow, MonoidHom.pow_apply, hA]
  rw [sectionMap_mul, he, map_one, one_mul, mul_pow, map_mul]

include hG in
/-- A character of the linear center trivial on the roots of unity admits a genuine
compatible character of the covering center in every positive rank. -/
theorem exists_kpCompatibleCentralCharacter (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ω : Fˣ →* ℂˣ) (hω : ∀ ζ : rootsOfUnity n F, ω ζ = 1) :
    ∃ ωt : Subgroup.center G.Extension →* ℂˣ,
      (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) ∧
      ∀ z, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z := by
  let : CommGroup (Subgroup.center G.Extension) :=
    { (inferInstance : Group (Subgroup.center G.Extension)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  obtain ⟨p, hp⟩ := exists_kpScalarPowerHom hA H c G hG
  let j := (inl G).codRestrict (Subgroup.center G.Extension) G.inl_mem_center
  let f : rootsOfUnity n F × Fˣ →* Subgroup.center G.Extension :=
    (j.comp (MonoidHom.fst (rootsOfUnity n F) Fˣ)) * (p.comp (MonoidHom.snd (rootsOfUnity n F) Fˣ))
  let χ : rootsOfUnity n F × Fˣ →* ℂˣ :=
    (ε.val.comp (MonoidHom.fst (rootsOfUnity n F) Fˣ)) * (ω.comp (MonoidHom.snd (rootsOfUnity n F) Fˣ))
  have hk : f.ker ≤ χ.ker := by
    rintro ⟨a, z⟩ h
    change j a * p z = 1 at h
    rw [hp] at h
    have he : inl G a * scalarPowerLift G n z = 1 := congrArg Subtype.val h
    have hz := congrArg (projection G) he
    rw [map_mul, projection_inl, one_mul, projection_scalarPowerLift, map_one] at hz
    have hzn : z ^ n = 1 := GeneralLinear.scalar_injective hr (hz.trans (map_one scalar).symm)
    rw [scalarPowerLift_eq_one G hzn, mul_one] at he
    have ha := inl_injective G (he.trans (map_one (inl G)).symm)
    change ε.val a * ω z = 1
    rw [ha, map_one, one_mul]
    exact hω ⟨z, hzn⟩
  obtain ⟨ωt, ht⟩ := exists_complexCharacter_of_ker_le f χ hk
  refine ⟨ωt, fun a => ?_, fun z => ?_⟩
  · change ωt (j a) = ε.val a
    simpa [f, χ] using ht (a, 1)
  · rw [← hp]
    simpa [f, χ] using ht (1, z)

/-- The twisted Steinberg cocycle has the required diagonal restriction. -/
theorem twistedSteinberg_torusLaw [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) (t u : Fin r → Fˣ) :
    (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, ← mul_inv, kpHilbertPairing_mul_swap hζ H hH, inv_one]
  rw [CentralTwoCocycle.pointwiseMul_apply,
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew,
    determinantTwist_apply, determinant_diagonalUnits, determinant_diagonalUnits,
    torusPairing_apply, zpow_zero, mul_one, torusPairing_apply]
  rfl

end Langlands.KazhdanPatterson
