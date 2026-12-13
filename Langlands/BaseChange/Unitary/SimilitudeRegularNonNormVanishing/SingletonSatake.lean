import Langlands.BaseChange.Unitary.SimilitudeChartProductSatake
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeTwist

/-! # The Satake integral in the singleton chart -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- View the datum as a product chart with one relative group and ground field `F`. -/
abbrev singletonSatakeChart : SimilitudeChartDatum (F₀ := F) (fun _ : Unit => F) n where
  extension := D.extension
  degree := D.degree
  generator := D.generator
  cyclic := D.cyclic
  relative _ := D
  degree_eq _ := rfl
  tensor _ := (Algebra.TensorProduct.lid F D.extension.L).toRingEquiv
  tensor_left _ a := by
    change a • (1 : D.extension.L) = _
    rw [Algebra.smul_def, mul_one]
  tensor_generator _ a s := map_smul D.generator a s

variable [NeZero n]

/-- The singleton external product of a spherical function is spherical. -/
theorem piTensor_singleton_mem_biInvariant {f : SchwartzBruhat D.base.G}
    (hf : f ∈ Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup) :
    SchwartzBruhat.piTensor (fun _ : Unit => f) ∈
      Hecke.TestFunction.biInvariant D.singletonSatakeChart.K₀ D.singletonSatakeChart.K₀ := by
  have h (k : D.singletonSatakeChart.K₀) : k.val () ∈ D.base.K.subgroup := k.property () trivial
  constructor
  · intro k x
    rw [SchwartzBruhat.piTensor_apply, SchwartzBruhat.piTensor_apply, Fintype.prod_unique,
      Fintype.prod_unique, Pi.mul_apply]
    exact hf.1 ⟨k.val (), h k⟩ (x ())
  · intro k x
    rw [SchwartzBruhat.piTensor_apply, SchwartzBruhat.piTensor_apply, Fintype.prod_unique,
      Fintype.prod_unique, Pi.mul_apply]
    exact hf.2 ⟨k.val (), h k⟩ (x ())

/- The restriction can be written using the constant inclusion because the index is a singleton. -/
def singletonTorusCharacter (χ : (Unit → D.base.T) →* ℂˣ) : D.base.T →* ℂˣ :=
  χ.comp (MonoidHom.pi fun _ : Unit => MonoidHom.id D.base.T)

set_option maxHeartbeats 1000000 in
/-- The product Satake integral in the singleton chart is the original Satake integral. -/
theorem satakeTransform₀_piTensor_singleton (f : SchwartzBruhat D.base.G)
    (χ : (Unit → D.base.T) →* ℂˣ) :
    D.singletonSatakeChart.satakeTransform₀ (SchwartzBruhat.piTensor (fun _ : Unit => f)) χ =
      D.base.satakeTransform f (D.singletonTorusCharacter χ) := by
  rw [D.singletonSatakeChart.satakeTransform₀_piTensor, Fintype.prod_unique]
  congr 1

set_option maxHeartbeats 1000000 in
theorem unramified_factorCharacter_singleton
    (χ : D.singletonSatakeChart.UnramifiedProductCharacter) :
    ∀ t ∈ D.base.torusLevel.subgroup, D.singletonTorusCharacter χ.val t = 1 := by
  intro t ht
  exact χ.property (fun _ => t) (fun _ _ => ht)

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
