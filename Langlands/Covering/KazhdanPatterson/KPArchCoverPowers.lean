import Langlands.Covering.KazhdanPatterson.KPArchScaledTensor
import Langlands.Covering.KazhdanPatterson.KPArchCoverTensor

/-! # Normalized powers on the purely archimedean cover -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson
open KTheory NumberField Filter Global RealReductive _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "I" => NumberField.InfinitePlace K

section Assembly
variable {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ j, TopologicalSpace (D.localCocycle j).Extension] [∀ j, IsTopologicalGroup (D.localCocycle j).Extension]
  (ho : ∀ᶠ j in cofinite, IsOpen (D.liftedLevel j : Set (D.localCocycle j).Extension))
  (hp : ∀ j, IsLocalHomeomorph (projection (D.localCocycle j)))

include ho hp in
theorem isProperMap_kpArchAssembly :
    letI := D.adelicTopology
    IsProperMap (kpArchAssembly D) := by
  let := D.adelicTopology
  have hq := isOpenQuotientMap_kpArchAssembly D ho hp
  apply Global.isProperMap_groupHom_of_finiteKernel hq.continuous hq.isOpenMap hq.surjective
  refine (Set.finite_range (fun a : I → A => fun v : I => inl (D.localCocycle (.inr v)) (a v))).subset ?_
  intro x hx
  have he : kpArchAssembly D x = 1 := hx
  refine ⟨fun v => (x v).left, funext fun v => NormalizedTwoCocycle.Extension.ext rfl ?_⟩
  rw [← kpArchAssembly_right, he]
  rfl
end Assembly

namespace KPArchRadial
open ComplexPlace
variable [IsTotallyComplex K] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ]
local notation "T" => kpPureArchimedeanSubgroup C.datum
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension

/-- The matching cover powers assembled over the infinite places. -/
def archCoverPower (R : I → ℝ) (j : ℕ) : T → ℂ :=
  kpArchTensor C.datum C.ε.val⁻¹ fun v => coverPower (IsTotallyComplex.isComplex v) C μ (R v) j

theorem archCoverPower_assembly (R : I → ℝ) (j : ℕ) (x : ∀ v : I, (E) v) :
    archCoverPower C μ R j (kpArchAssembly C.datum x) =
      ∏ v, coverPower (IsTotallyComplex.isComplex v) C μ (R v) j (x v) := by
  apply kpArchTensor_assembly
  exact fun v => coverTest_anti (IsTotallyComplex.isComplex v) C _

/-- For an arbitrary Haar measure the cover powers have a common scale for all radii. -/
theorem archCoverPower_scaled :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    letI := C.datum.adelic_isTopologicalGroup C.levels
    ∀ [MeasurableSpace T] [BorelSpace T] (m : Measure T) [IsHaarMeasure m],
      ∃ b : ℝ, ∀ R, IsScaledPowerFamily m (archCoverPower C μ R) b := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro _ _ m _
  have ht := kpPureArchimedeanCover K n r _ C.datum C.levels C.proj
  have : LocallyCompactSpace (InfiniteAdelicGL K r) := (infiniteAdelicGLRealReductive K r).locallyCompactSpace
  have : LocallyCompactSpace T := ht.1.locallyCompactSpace
  have : T2Space T := ht.2.1
  have : SecondCountableTopology T := ht.2.2.1
  have hl (v : I) := cover_topology (IsTotallyComplex.isComplex v) C
  have : ∀ v : I, T2Space ((E) v) := fun v => (hl v).1
  have : ∀ v : I, LocallyCompactSpace ((E) v) := fun v => (hl v).2.1
  have : ∀ v : I, SecondCountableTopology ((E) v) := fun v => (hl v).2.2
  let : ∀ v : I, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : I, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  let η : ∀ v : I, Measure ((E) v) := fun _ => haar
  have : ∀ v : I, IsHaarMeasure (η v) := fun _ => by unfold η; infer_instance
  obtain ⟨d, _, hd⟩ := exists_scaled_tensor (kpArchAssembly C.datum) η m
    (isProperMap_kpArchAssembly C.datum C.levels C.proj) (kpArchAssembly_surjective C.datum)
  have hlocal (v : I) : ∃ a : ℝ, ∀ R, IsScaledPowerFamily (η v)
      (coverPower (IsTotallyComplex.isComplex v) C μ R) a :=
    coverPower_scaled (IsTotallyComplex.isComplex v) C μ (η v)
  choose a ha using hlocal
  exact ⟨d * ∏ v, a v, fun R => hd _ _ a (fun v => ha v (R v)) (archCoverPower_assembly C μ R)⟩

end KPArchRadial
end Langlands.KazhdanPatterson
