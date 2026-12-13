import Langlands.Covering.KazhdanPatterson.KPAmbientBlockScalarCommutator
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.Covering.KazhdanPatterson.KPSphericalCartan

/-! # Evaluation of a centralizer character on determinant generators -/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl inl_injective sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)

/-- Simultaneous conjugation of commuting base points preserves the ratio defining
the commutator of their lifts. -/
theorem cocycle_div_swap_conj_of_commute (a y x : G) (h : Commute y x) :
    σ (a * y * a⁻¹, a * x * a⁻¹) / σ (a * x * a⁻¹, a * y * a⁻¹) = σ (y, x) / σ (x, y) := by
  let T := sectionMap σ a
  let Y := sectionMap σ y
  let X := sectionMap σ x
  let b := σ (y, x) / σ (x, y)
  have h₀ : ⁅Y, X⁆ = inl σ b := σ.commutator_of_commute Y X h
  have h₁ : Commute (T * Y * T⁻¹).right (T * X * T⁻¹).right := by
    change Commute (a * y * a⁻¹) (a * x * a⁻¹)
    exact h.map (MulAut.conj a).toMonoidHom
  apply inl_injective σ
  calc
    _ = ⁅T * Y * T⁻¹, T * X * T⁻¹⁆ := (σ.commutator_of_commute _ _ h₁).symm
    _ = T * ⁅Y, X⁆ * T⁻¹ := by simp only [commutatorElement_def]; group
    _ = inl σ b := by
      have hb : Commute T (inl σ b) :=
        Subgroup.mem_center_iff.mp (σ.inl_mem_center b) T
      rw [h₀, hb.eq, mul_assoc, mul_inv_cancel, mul_one]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits exists_zpow_mul_unit IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel

attribute [local instance] trivialCoefficientAction

section Integral

variable {G A : Type*} [Group G] [CommGroup A] [TopologicalSpace G]
  (σ : CentralTwoCocycle G A)

/-- The centralizer character is trivial on a commuting pair in the base of a splitting. -/
theorem centralizerCommutatorCharacter_eq_one_of_mem_split
    (D : LocalSplitData (projection σ)) {y : G} (hy : y ∈ D.base)
    (x : Subgroup.centralizer ({y} : Set G)) (hx : (x : G) ∈ D.base) :
    σ.centralizerCommutatorCharacter y x = 1 := by
  let y' : D.base := ⟨y, hy⟩
  let x' : D.base := ⟨x, hx⟩
  have h : Commute y' x' := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
  have hproj : projection σ (D.lift x') ∈
      Subgroup.centralizer ({projection σ (D.lift y')} : Set G) := by
    simpa only [D.projects] using x.property
  have hc := (centralizerCommutatorCharacter_eq_one_iff σ (D.lift y') (D.lift x') hproj).mpr
    (h.map D.lift)
  simpa only [CentralTwoCocycle.centralizerCommutatorCharacter_apply, D.projects] using hc

end Integral

section Determinants

variable {E : Type*} [Field E] {m : ℕ}

private theorem det_single_diagonal (i : Fin m) (u : Eˣ) :
    determinant (diagonalUnits (Pi.mulSingle i u)) = u := by
  rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']

variable {A : Type*} [CommGroup A] [ValuativeRel E]

private theorem character_eq_comp_determinant_of_generators
    (χ : GeneralLinear m E →* A) (ω : Eˣ →* A)
    (e : ℕ) (he : (e : E) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (i : Fin m) {ϖ : Eˣ} (hϖ : IsUniformizingElement (valuation E) ϖ)
    (hπ : χ (diagonalUnits (Pi.mulSingle i ϖ)) = ω ϖ)
    (hu : ∀ u : Eˣ, valuation E (u : E) = 1 → χ (diagonalUnits (Pi.mulSingle i u)) = ω u) :
    χ = ω.comp determinant := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let L : Eˣ →* GeneralLinear m E :=
    diagonalUnits.comp (MonoidHom.mulSingle (fun _ : Fin m => Eˣ) i)
  have hL (u : Eˣ) : determinant (L u) = u := det_single_diagonal i u
  have hgen (u : Eˣ) : χ (L u) = ω u := by
    obtain ⟨k, v, hv, rfl⟩ := exists_zpow_mul_unit hϖ u
    simp only [map_mul, map_zpow]
    rw [show χ (L ϖ) = ω ϖ from hπ, show χ (L v) = ω v from hu v hv]
  ext g
  have hg : g * (L (determinant g))⁻¹ ∈ determinantPowerSubgroup e m E := by
    refine (mem_determinantPowerSubgroup e m _).mpr ⟨1, ?_⟩
    rw [map_mul, map_inv, hL, mul_inv_cancel, one_pow]
  have hz := character_trivial_on_determinantPowerSubgroup hm he hexp χ hg
  rw [map_mul, map_inv, hgen, ← div_eq_mul_inv, div_eq_one] at hz
  exact hz

end Determinants

/-- On a factor of the centralizer of `s ^ e`, conjugation of the power lift has the
character `ω` evaluated on the determinant. -/
def HasKPIntegralCentralizerWeight {F E A : Type*} [Field F] [Field E] [CommGroup A]
    {r m e : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) A) (s : GeneralLinear r F)
    (ρ : GeneralLinear m E →* Subgroup.centralizer ({s ^ e} : Set (GeneralLinear r F)))
    (ω : Eˣ →* A) : Prop :=
  (σ.centralizerCommutatorCharacter (s ^ e)).comp ρ = ω.comp determinant

section BlockGenerator

variable {F E A : Type*} [Field F] [Field E] [CommGroup A] [TopologicalSpace F]
  [ValuativeRel E] {r m e : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- An integral splitting deals with the determinant units. In a block chart where
the uniformizer representative is a block scalar, the remaining value is the
inverse product of the Hilbert symbols of the block determinants and entries. -/
theorem kpIntegralCentralizerWeight_of_blockScalar_uniformizer
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (heF : (e : F) ≠ 0) (heE : (e : E) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (D : LocalSplitData (projection σ)) (s : GeneralLinear r F) (hs : s ∈ D.base)
    (ρ : GeneralLinear m E →* Subgroup.centralizer ({s ^ e} : Set (GeneralLinear r F)))
    (i : Fin m) {ϖ : Eˣ} (hϖ : IsUniformizingElement (valuation E) ϖ)
    (hunit : ∀ u : Eˣ, valuation E (u : E) = 1 →
      (ρ (diagonalUnits (Pi.mulSingle i u)) : GeneralLinear r F) ∈ D.base)
    (B : BlockShape r) (z : B.Levi F) (t : Fin B.length → Fˣ) (a : GeneralLinear r F)
    (hz : a * (s ^ e) * a⁻¹ = B.leviEmbedding F z)
    (ht : a * (ρ (diagonalUnits (Pi.mulSingle i ϖ)) : GeneralLinear r F) * a⁻¹ = B.blockScalar F t)
    (ω : Eˣ →* A) (hω : ∀ u : Eˣ, valuation E (u : E) = 1 → ω u = 1)
    (hπ : ω ϖ = (∏ j, H (determinant (z j)) (t j))⁻¹) :
    HasKPIntegralCentralizerWeight σ s ρ ω := by
  apply character_eq_comp_determinant_of_generators _ _ e heE hexp i hϖ
  · let x := ρ (diagonalUnits (Pi.mulSingle i ϖ))
    have hc : Commute (s ^ e) (x : GeneralLinear r F) :=
      (show Commute (x : GeneralLinear r F) (s ^ e) from
        Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
    have h := σ.cocycle_div_swap_conj_of_commute a (s ^ e) x hc
    have hd : determinant (B.leviEmbedding F z) = determinant s ^ e := by
      rw [← hz, map_mul, map_mul, map_pow, map_inv, mul_comm (determinant a), mul_assoc,
        mul_inv_cancel, mul_one]
    change σ (s ^ e, x) / σ (x, s ^ e) = ω ϖ
    rw [← h, hz, ht, hπ, ambientCocycleRatio_blockScalar_of_det_power B σ H c hσ hskew e heF
      hexp z t (determinant s) hd]
  · intro u hu
    rw [hω u hu]
    exact centralizerCommutatorCharacter_eq_one_of_mem_split σ D (D.base.pow_mem hs e)
      (ρ (diagonalUnits (Pi.mulSingle i u))) (hunit u hu)

end BlockGenerator

end Langlands.KazhdanPatterson

#check Langlands.KazhdanPatterson.HasKPIntegralCentralizerWeight
