import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # Genuine central characters in rank two with twist zero -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (hG : ∀ t u : Fin 2 → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

include hA hG in
/-- The cocycle section is multiplicative on scalar `n`-th powers. -/
theorem rankTwo_scalarPowerLift_mul (x y : Fˣ) :
    scalarPowerLift G n (x * y) = scalarPowerLift G n x * scalarPowerLift G n y := by
  have ht : G (scalar (x ^ n), scalar (y ^ n)) = 1 := by
    rw [← diagonalUnits_const_eq_scalar, ← diagonalUnits_const_eq_scalar, hG]
    change torusPairing H 0 ((fun _ : Fin 2 => x) ^ n) _ = 1
    rw [map_pow, MonoidHom.pow_apply, hA]
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 = 1 * 1 * G (scalar (x ^ n), scalar (y ^ n))
    rw [ht, one_mul, one_mul]
  · change scalar ((x * y) ^ n) = scalar (x ^ n) * scalar (y ^ n)
    rw [mul_pow, map_mul]

/-- The homomorphism `z ↦ s(zⁿ)` into the centre for the untwisted torus law. -/
def rankTwoScalarPowerHom (hdiag : ∀ t u : Fin 2 → Fˣ,
    G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u) :
    Fˣ →* Subgroup.center G.Extension where
    toFun z := ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩
    map_one' := Subtype.ext (by simp [scalarPowerLift]; rfl)
    map_mul' x y := Subtype.ext (rankTwo_scalarPowerLift_mul hA H G hdiag x y)

/-- Restriction along the scalar power map yields a character trivial on `μ_n`. -/
theorem rankTwo_centralCharacter_restrict
    (ωt : Subgroup.center G.Extension →* ℂˣ) (hdiag : ∀ t u : Fin 2 → Fˣ,
      G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u) :
    ∃ ω : Fˣ →* ℂˣ, (∀ a : rootsOfUnity n F, ω a = 1) ∧
      ∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z := by
  let f := rankTwoScalarPowerHom hA H G hdiag
  refine ⟨ωt.comp f, fun a => ?_, fun _ => rfl⟩
  have he : f a = 1 := Subtype.ext (by
    change sectionMap G (scalar ((a : Fˣ) ^ n)) = 1
    rw [a.property, map_one]; rfl)
  rw [MonoidHom.comp_apply, he, map_one]

include hn hG in
/-- There is a unique genuine extension of each even character through the scalar power map. -/
theorem rankTwo_centralCharacter_existsUnique
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ)
    (he : ∀ a : rootsOfUnity n F, ω a = 1) :
    ∃! ωt : Subgroup.center G.Extension →* ℂˣ,
      (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) ∧
      ∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z := by
  let i : rootsOfUnity n F →* Subgroup.center G.Extension :=
    (inl G).codRestrict _ G.inl_mem_center
  let s := rankTwoScalarPowerHom hA H G hG
  let p : rootsOfUnity n F × Fˣ →* Subgroup.center G.Extension := {
    toFun x := i x.1 * s x.2
    map_one' := by simp
    map_mul' x y := by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
      rw [← mul_assoc (i y.1), show i y.1 * s x.2 = s x.2 * i y.1 from
        Subtype.ext (Subgroup.mem_center_iff.mp (s x.2).property _), mul_assoc] }
  let χ := ε.val.coprod ω
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨a, ha, z, hz⟩ := (cover_mem_center_iff_scalar_power G H 0 hG (by decide)
      hskew n hn hA hrad x.val).mp x.property
    norm_num at hz
    refine ⟨(x.val.left, z), Subtype.ext ?_⟩
    change inl G x.val.left * sectionMap G (scalar (z ^ n)) = x.val
    rw [hz, ← ha, inl_mul_sectionMap]
  have hk : p.ker ≤ χ.ker := by
    rintro ⟨a, z⟩ h
    have hx : inl G a * sectionMap G (scalar (z ^ n)) = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp h)
    have hext := inl_mul_sectionMap G (⟨a, scalar (z ^ n)⟩ : G.Extension)
    have hpair := hext.symm.trans hx
    have ha : a = 1 := congrArg (fun x : G.Extension => x.left) hpair
    have hz : z ^ n = 1 := by
      apply Units.ext
      exact congrArg (fun x : G.Extension => x.right 0 0) hpair
    change ε.val a * ω z = 1
    rw [ha, map_one, one_mul]
    exact he ⟨z, hz⟩
  let ωt := p.liftOfSurjective hp ⟨χ, hk⟩
  have hωt (a z) : ωt (i a * s z) = ε.val a * ω z :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (a, z)
  refine ⟨ωt, ⟨fun a => ?_, fun z => ?_⟩, ?_⟩
  · change ωt (i a) = ε.val a
    simpa only [map_one, mul_one] using hωt a 1
  · change ωt (s z) = ω z
    simpa only [map_one, one_mul] using hωt 1 z
  · rintro ω' ⟨hi, hs⟩
    apply MonoidHom.ext
    intro x
    obtain ⟨⟨a, z⟩, rfl⟩ := hp x
    change ω' (i a * s z) = ωt (i a * s z)
    rw [map_mul, hωt, show ω' (i a) = _ from hi a, show ω' (s z) = _ from hs z]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n]

/-- The torus hypothesis for the factor set in the rank-two local correspondence. -/
theorem rankTwo_untwisted_diagonal (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) (t u : Fin 2 → Fˣ) :
    (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H 0)
        (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
  rw [CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zpow_zero, mul_one]
  refine steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) ?_ t u
  intro x y
  simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH x y, inv_inv, inv_mul_cancel]

end Langlands.KazhdanPatterson
