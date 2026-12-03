import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.CoveredLeviCenter
import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension

/-! # Commutators with block-scalar elements of the covered Levi

In the block model of the covered standard Levi, the commutator of a lift of the matrix that is
the scalar `ν` in block `a` and the identity elsewhere with an arbitrary element `g` is the
coefficient `H(ν, det(g)^(r_a(2c+1)) · det(g_a)⁻¹)`, where `r_a` is the size of block `a`. The
commutator character is multiplicative in the central base point. The comparison with the
ambient cover transports these commutators with the same coefficients.
-/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl sectionMap inl_injective)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A]

/-- The commutator of the canonical lift of a central element `z` with any element `x` of the
extension is the coefficient `σ.centralCommutatorCharacter z` of the base point of `x`. -/
theorem commutatorElement_sectionMap_of_center (σ : CentralTwoCocycle G A)
    (z : Subgroup.center G) (x : σ.Extension) :
    ⁅sectionMap σ z.val, x⁆ = inl σ (σ.centralCommutatorCharacter z x.right) :=
  commutator_of_commute σ _ x (Subgroup.mem_center_iff.mp z.property x.right).symm

/-- The commutator characters of the central elements, as a homomorphism on the centre. -/
def centralCommutatorHom (σ : CentralTwoCocycle G A) : Subgroup.center G →* G →* A where
  toFun := σ.centralCommutatorCharacter
  map_one' := by
    ext g
    rw [centralCommutatorCharacter_apply]
    simp
  map_mul' z z' := MonoidHom.ext fun g => σ.centralCommutatorCharacter_mul z z' g

@[simp]
theorem centralCommutatorHom_apply (σ : CentralTwoCocycle G A) (z : Subgroup.center G) :
    σ.centralCommutatorHom z = σ.centralCommutatorCharacter z := rfl

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (c : ℤ)

/-- The unit `det(g)^(r_a(2c+1)) · det(g_a)⁻¹` attached to an element `g` of the standard Levi
and a block `a`, where `det(g)` is the product of the block determinants. -/
def blockScalarCommutatorUnit (a : Fin B.length) : B.Levi F →* Fˣ :=
  (diagonalDeterminant.comp (blockDeterminants B)) ^ ((B.size a : ℤ) * (2 * c + 1)) /
    (Pi.evalMonoidHom (fun _ : Fin B.length => Fˣ) a).comp (blockDeterminants B)

theorem blockScalarCommutatorUnit_apply (a : Fin B.length) (g : B.Levi F) :
    blockScalarCommutatorUnit B c a g =
      (∏ i, determinant (g i)) ^ ((B.size a : ℤ) * (2 * c + 1)) / determinant (g a) :=
  rfl

/-- The matrix that is the scalar `ν` in block `a` and the identity elsewhere is central in the
standard Levi. -/
theorem leviBlockInclusion_scalar_mem_center (a : Fin B.length) (ν : Fˣ) :
    leviBlockInclusion B a (scalar ν) ∈ Subgroup.center (B.Levi F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  funext i
  change g i * (Pi.mulSingle a (scalar ν) : B.Levi F) i =
    (Pi.mulSingle a (scalar ν) : B.Levi F) i * g i
  by_cases h : i = a
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact Subgroup.mem_center_iff.mp (scalarToCenter ν).property (g i)
  · rw [Pi.mulSingle_eq_of_ne h, mul_one, one_mul]

theorem determinant_scalar_eq_pow (n : ℕ) (ν : Fˣ) :
    determinant (scalar ν : GeneralLinear n F) = ν ^ n := by
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

private theorem blockScalarCommutatorUnit_leviBlockInclusion (a b : Fin B.length)
    (g : GeneralLinear (B.size b) F) :
    blockScalarCommutatorUnit B c a (leviBlockInclusion B b g) =
      determinant g ^ ((B.size a : ℤ) * (2 * c + 1)) /
        (Pi.mulSingle b (determinant g) : Fin B.length → Fˣ) a := by
  have h : ∀ i, determinant ((leviBlockInclusion B b g) i) =
      (Pi.mulSingle b (determinant g) : Fin B.length → Fˣ) i :=
    fun i => congrFun (blockDeterminants_leviBlockInclusion B b g) i
  rw [blockScalarCommutatorUnit_apply]
  simp only [h, Fintype.prod_pi_mulSingle']

section BlockCover

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A)

/-- The commutator character of the block scalar `ν` in block `a` for the block cocycle. This is
the block form of Kaplan–Lapid–Zou (4.3b). -/
theorem blockLeviCocycle_centralCommutatorCharacter
    (hσ : ∀ i (t u : Fin (B.size i) → Fˣ),
      twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (a : Fin B.length) (ν : Fˣ) :
    (blockLeviCocycle B κ H c).centralCommutatorCharacter
        ⟨leviBlockInclusion B a (scalar ν), leviBlockInclusion_scalar_mem_center B a ν⟩ =
      (H ν).comp (blockScalarCommutatorUnit B c a) := by
  apply MonoidHom.pi_ext
  intro b g
  rw [CentralTwoCocycle.centralCommutatorCharacter_apply, MonoidHom.comp_apply,
    show (Pi.mulSingle b g : B.Levi F) = leviBlockInclusion B b g from rfl,
    blockScalarCommutatorUnit_leviBlockInclusion]
  by_cases hb : b = a
  · subst hb
    rw [blockLeviCocycle_single, blockLeviCocycle_single, Pi.mulSingle_eq_same]
    have h := scalarCommutatorCharacter_eq (H := H) (c := c) (twistedBlockCocycle B κ H c b)
      (hσ b) hskew e he hexp ν g
    rw [CentralTwoCocycle.centralCommutatorCharacter_apply] at h
    change (twistedBlockCocycle B κ H c b) (scalar ν, g) /
      (twistedBlockCocycle B κ H c b) (g, scalar ν) = _
    refine h.trans ?_
    rw [map_div, map_zpow, zpow_sub_one, div_eq_mul_inv]
  · rw [blockLeviCocycle_cross_ratio B κ H c hskew (Ne.symm hb), Pi.mulSingle_eq_of_ne' hb,
      div_one, map_zpow, determinant_scalar_eq_pow, map_pow, MonoidHom.pow_apply, ← zpow_natCast,
      ← zpow_mul]

end BlockCover

/-- The block scalar that is `ν` in block `a` and `1` elsewhere is the scalar `ν` in block `a`
and the identity elsewhere. -/
theorem blockScalarToCenter_mulSingle (a : Fin B.length) (ν : Fˣ) :
    B.blockScalarToCenter F (Pi.mulSingle a ν) =
      ⟨leviBlockInclusion B a (scalar ν), leviBlockInclusion_scalar_mem_center B a ν⟩ := by
  apply Subtype.ext
  funext b
  change scalar ((Pi.mulSingle a ν : Fin B.length → Fˣ) b) =
    (Pi.mulSingle a (scalar ν) : B.Levi F) b
  by_cases hb : b = a
  · subst hb
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hb, Pi.mulSingle_eq_of_ne hb, map_one]


section Levi

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A)
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))

/-- Every element of the covered Levi is the image of an element of the block model. -/
theorem toMonoidHom_coveredLeviBlockProjection (x : leviPreimage B σ) :
    m.toMonoidHom ⟨(x : σ.Extension).left / m.cochain (coveredLeviBlockProjection B σ x),
      coveredLeviBlockProjection B σ x⟩ = x := by
  apply NormalizedTwoCocycle.Extension.ext
  · change (x : σ.Extension).left / m.cochain (coveredLeviBlockProjection B σ x) *
      m.cochain (coveredLeviBlockProjection B σ x) = _
    exact div_mul_cancel _ _
  · exact leviEmbedding_coveredLeviBlockProjection B σ x

/-- The lift to the covered Levi of a central element of the standard Levi, through the canonical
section of the block model. -/
def coveredLeviCentralLift (z : Subgroup.center (B.Levi F)) : leviPreimage B σ :=
  ⟨m.toMonoidHom (NormalizedTwoCocycle.Extension.sectionMap (blockLeviCocycle B κ H c) z.val),
    ⟨z.val, rfl⟩⟩

/-- The commutator in the covered Levi of the lift of a central element `z` of the standard Levi
with any element `x` is the coefficient given by the commutator character of `z` at the block
coordinates of `x`. -/
theorem commutatorElement_coveredLeviCentralLift (z : Subgroup.center (B.Levi F))
    (x : leviPreimage B σ) :
    ⁅coveredLeviCentralLift B c κ H σ m z, x⁆ =
      leviPreimageCoefficientInclusion B σ
        ((blockLeviCocycle B κ H c).centralCommutatorCharacter z
          (coveredLeviBlockProjection B σ x)) := by
  apply Subtype.ext
  change (leviPreimage B σ).subtype ⁅coveredLeviCentralLift B c κ H σ m z, x⁆ = _
  rw [map_commutatorElement]
  change ⁅m.toMonoidHom (NormalizedTwoCocycle.Extension.sectionMap (blockLeviCocycle B κ H c) z.val),
    (x : σ.Extension)⁆ = inl σ _
  conv_lhs => rw [← toMonoidHom_coveredLeviBlockProjection B c κ H σ m x]
  rw [← map_commutatorElement, CentralTwoCocycle.commutatorElement_sectionMap_of_center,
    NormalizedTwoCocycle.MapData.toMonoidHom_inl]
  rfl

end Levi

end Langlands.KazhdanPatterson
