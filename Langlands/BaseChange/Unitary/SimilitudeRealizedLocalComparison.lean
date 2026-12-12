import Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality
import Langlands.BaseChange.Unitary.SimilitudeNormComparison
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Representation.RankinSelberg.FieldTransport.Padic

/-! # The realized local similitude comparison with levels and Haar measures -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField MeasureTheory _root_.Algebra
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

private def imageLevel {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X]
    [TopologicalSpace Y] (a : X ≃ₜ* Y) (K : CompactOpenLevel X) : CompactOpenLevel Y where
  openSubgroup := K.openSubgroup.comap a.symm.toMulEquiv.toMonoidHom a.symm.continuous
  isCompact := a.symm.toHomeomorph.isCompact_preimage.mpr K.isCompact

private theorem mem_imageLevel_iff {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X]
    [TopologicalSpace Y] (a : X ≃ₜ* Y) (K : CompactOpenLevel X) (x : X) :
    a x ∈ (imageLevel a K).subgroup ↔ x ∈ K.subgroup := by
  change a.symm (a x) ∈ K.subgroup ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ} [NeZero n]
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "P₀" => PlaceGroupPoints k G₀ (Sum.inr D.v₀)
local notation "P₁" => PlaceGroupPoints k G₁ (Sum.inr D.v₀)
local notation "ι₀" => affinePointsTarget G₀ (AffineWeil.unit k L G₀) (CommAlgCat.of k K₀)
local notation "γ₀" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))

/-- At the distinguished finite place, the actual base and restricted groups, with their
Weil unit and generator, are modeled by the two unramified matrix groups. -/
structure SimilitudeRealizedLocalComparison where
  base : E.base.G ≃ₜ* P₀
  upper : E.upper.G ≃ₜ* P₁
  baseChange (x : E.base.G) : upper (E.baseChange x) = ι₀ (base x)
  action (x : E.upper.G) : upper (E.action x) = realizedWeilGenerator D (upper x)
  degree : E.degree = l

/-- The realization isomorphisms and a maximal-Witt chart give the local comparison.
The upper chart is the extension of the chosen base chart. -/
def similitudeRealizedLocalComparison (α : F ≃+* K₀) (β : E.base.M ≃+* Z₀)
    (e : E.extension.L ≃+* T₀) (hα : Continuous α) (hα' : Continuous α.symm)
    (hβ : ∀ x : F, β (E.base.scalar x) = algebraMap K₀ Z₀ (α x))
    (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
      localConjugation k M D.v₀ (β z))
    (he : ∀ x : F, e (algebraMap F E.extension.L x) = algebraMap K₀ T₀ (α x))
    (hact : ∀ s : E.extension.L, e (E.generator s) = γ₀ (e s)) :
    SimilitudeRealizedLocalComparison D E := by
  let q := Classical.choose D.quasiSplitAtPrescribed
  have hq := (Classical.choose_spec D.quasiSplitAtPrescribed).2
  exact
    { base := realizedBaseGroupComparison D E α β hα hα' hβ hconj q hq
      upper := realizedUpperGroupComparison D E α β e hα hα' hβ hconj he q hq
      baseChange := realizedUpperGroupComparison_baseChange D q E α β e hα hα' hβ hconj he hq
      action := realizedUpperGroupComparison_action D q E α β e hα hα' hβ hconj he hq hact
      degree := E.cyclic.2.1.symm.trans
        ((Algebra.finrank_eq_of_equiv_equiv α e (RingHom.ext fun x => (he x).symm)).trans
          (Module.finrank_baseChange.trans D.cyclic.2.1)) }

namespace SimilitudeRealizedLocalComparison

variable {D E} (Q : SimilitudeRealizedLocalComparison D E)

/-- The matrix hyperspecial level in the actual base group. -/
def baseLevel : CompactOpenLevel P₀ := imageLevel Q.base E.base.K

/-- The matrix hyperspecial level in the actual restricted group. -/
def upperLevel : CompactOpenLevel P₁ := imageLevel Q.upper E.upper.K

@[simp] theorem base_mem_level (x : E.base.G) :
    Q.base x ∈ Q.baseLevel.subgroup ↔ x ∈ E.base.K.subgroup :=
  mem_imageLevel_iff Q.base E.base.K x

@[simp] theorem upper_mem_level (x : E.upper.G) :
    Q.upper x ∈ Q.upperLevel.subgroup ↔ x ∈ E.upper.K.subgroup :=
  mem_imageLevel_iff Q.upper E.upper.K x

/-- The upper hyperspecial level is invariant under the actual generator. -/
theorem action_mem_level (y : P₁) :
    realizedWeilGenerator D y ∈ Q.upperLevel.subgroup ↔ y ∈ Q.upperLevel.subgroup := by
  obtain ⟨x, rfl⟩ := Q.upper.surjective y
  rw [← Q.action, Q.upper_mem_level, Q.upper_mem_level, E.action_mem_hyperspecial_iff]

/-- The Weil unit preserves and reflects membership in the two hyperspecial levels. -/
theorem unit_mem_level (y : P₀) :
    ι₀ y ∈ Q.upperLevel.subgroup ↔ y ∈ Q.baseLevel.subgroup := by
  obtain ⟨x, rfl⟩ := Q.base.surjective y
  rw [← Q.baseChange, Q.upper_mem_level, Q.base_mem_level, E.baseChange_mem_hyperspecial_iff]

/-- At the distinguished place the ordered norm has the global cyclic degree. -/
theorem norm (x : E.upper.G) :
    Q.upper (E.norm x) = orderedNorm (realizedWeilGenerator D) l (Q.upper x) := by
  rw [UnramifiedSimilitudeDatum.norm]
  exact (orderedNorm_hom Q.upper.toMulEquiv.toMonoidHom E.action (realizedWeilGenerator D)
    Q.action E.degree x).trans (congrArg (fun d => orderedNorm (realizedWeilGenerator D) d
      (Q.upper x)) Q.degree)

attribute [local instance] SimilitudeModel.borelMeasurableSpace SimilitudeModel.borelSpace

open Langlands.RankinSelberg in
/-- The volume-one Haar measure on the actual base group. -/
def baseHaar : Measure P₀ :=
  normalizedCompactOpenHaar Q.baseLevel.openSubgroup Q.baseLevel.isCompact

open Langlands.RankinSelberg in
/-- The volume-one Haar measure on the actual restricted group. -/
def upperHaar : Measure P₁ :=
  normalizedCompactOpenHaar Q.upperLevel.openSubgroup Q.upperLevel.isCompact

theorem baseHaar_volume : Q.baseHaar (Q.baseLevel.subgroup : Set P₀) = 1 :=
  Langlands.RankinSelberg.normalizedCompactOpenHaar_self _ _

theorem upperHaar_volume : Q.upperHaar (Q.upperLevel.subgroup : Set P₁) = 1 :=
  Langlands.RankinSelberg.normalizedCompactOpenHaar_self _ _

open Langlands.RankinSelberg.FieldTransport in
theorem baseHaar_preserving : MeasurePreserving Q.base E.base.normalizedHaar Q.baseHaar :=
  ⟨Q.base.continuous.measurable,
    normalizedCompactOpenHaar_map Q.base _ _ _ _ Q.base_mem_level⟩

open Langlands.RankinSelberg.FieldTransport in
theorem upperHaar_preserving : MeasurePreserving Q.upper E.upper.normalizedHaar Q.upperHaar :=
  ⟨Q.upper.continuous.measurable,
    normalizedCompactOpenHaar_map Q.upper _ _ _ _ Q.upper_mem_level⟩

end SimilitudeRealizedLocalComparison

end Langlands.BaseChange.Unitary
