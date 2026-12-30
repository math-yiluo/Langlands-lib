import Langlands.Stabilization.Ordinary.Spectral.LevelMeasures
import Langlands.Stabilization.Ordinary.Spectral.MeasuredSection
import Langlands.Stabilization.Ordinary.Spectral.ProductDensity
import Mathlib.Algebra.Group.Subgroup.Finite

/-! The product of the kernels of the individual contributions to the global height. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.QuotientIntegration Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

open CentralFibre CentralDatum.Level
attribute [local instance] Measures.haar secondCountableDomain MeasuredSection.finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "D" => Multiplicative (RealCharacterDual F G)

local instance : T2Space D := inferInstanceAs (T2Space (RealCharacterDual F G))

/-- Contribution of one place to the height for global rational characters. -/
def contribution (v : L.V) : PlaceGroupPoints F G v.val →* D :=
  (placesHeight F G L.V).comp (MonoidHom.mulSingle (fun w : L.V => PlaceGroupPoints F G w.val) v)

theorem continuous_contribution (v : L.V) : Continuous (contribution L v) :=
  (continuous_placesHeight F G L.V).comp
    (continuous_mulSingle (A := fun w : L.V => PlaceGroupPoints F G w.val) v)

abbrev localKernel (v : L.V) := (contribution L v).ker

theorem closed_local (v : L.V) :
    IsClosed (localKernel L v : Set (PlaceGroupPoints F G v.val)) :=
  isClosed_eq (continuous_contribution L v) continuous_const

/-- Vanishing of the contributions separately implies the level height condition. -/
theorem inside (y : ∀ v, localKernel L v) :
    (fun v => (y v).val) ∈ localDomain L.V A.Z := by
  have h : Subgroup.pi Set.univ (localKernel L) ≤ (placesHeight F G L.V).ker := by
    apply Subgroup.pi_le_iff.mpr
    rintro v _ ⟨z,hz,rfl⟩
    exact hz
  have h1 : placesHeight F G L.V (fun v => (y v).val) = 1 :=
    h (show (fun v => (y v).val) ∈ Subgroup.pi Set.univ (localKernel L) from
      fun v _ => (y v).property)
  change placesHeight F G L.V (fun v => (y v).val) ∈ (heights A.Z).toSubgroup
  rw [h1]
  exact Subgroup.one_mem _

def joint : L.Domain →* (L.V → D) where
  toFun g v := contribution L v (g.val v)
  map_one' := funext fun v => (contribution L v).map_one
  map_mul' g h := funext fun v => (contribution L v).map_mul (g.val v) (h.val v)

abbrev subgroup := (joint L).ker

theorem closed_subgroup : IsClosed (subgroup L : Set L.Domain) :=
  isClosed_eq (show Continuous (joint L) from continuous_pi fun v =>
    (continuous_contribution L v).comp ((continuous_apply v).comp continuous_subtype_val))
    continuous_const

/-- Product coordinates for the kernel on the level domain. -/
def coordinates : (∀ v, localKernel L v) ≃ₜ* subgroup L where
  toFun y := ⟨⟨_,inside L y⟩,funext fun v => (y v).property⟩
  invFun g v := ⟨g.val.val v,congrFun (show joint L g.val = 1 from g.property) v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_pi fun v =>
    continuous_subtype_val.comp (continuous_apply v)).subtype_mk _).subtype_mk _
  continuous_invFun := continuous_pi fun v =>
    ((continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

variable [LocallyOfFiniteType G.X.hom]
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]

private theorem countable (v : L.V) : SecondCountableTopology (localKernel L v) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (localKernel L v : Set (PlaceGroupPoints F G v.val))

attribute [local instance] countable

abbrev Base := LeftQuotient (subgroup L)

variable [MeasurableSpace (Base L)] [BorelSpace (Base L)]

def fibres (s : Base L → L.Domain) : ProductFibres L (Base L) where
  H := localKernel L
  closed := closed_local L
  inside := inside L
  sectionAt := s
  dy := dy

/-- Arbitrarily normalized local Haar measures determine a base measure and
measurable representatives realizing the product formula on the level domain. -/
theorem exists_fibres (m : L.Measures) (hG : IsConnectedReductive G) :
    ∃ (s : Base L → L.Domain) (ν : Measure (Base L)), Measurable s ∧
      (∀ x, leftQuotientMap (subgroup L) (s x)⁻¹ = x) ∧ SigmaFinite ν ∧
      MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg := by
  have := m.lc
  have := KernelRank.inversion m hG
  have : m.dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self m.dg]
    infer_instance
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : LocallyCompactSpace (subgroup L) := (closed_subgroup L).locallyCompactSpace
  let dh := (Measure.pi dy).map (coordinates L)
  have : dh.IsHaarMeasure := (coordinates L).isHaarMeasure_map (Measure.pi dy)
  obtain ⟨S⟩ := MeasuredSection.exists_of_normal (subgroup L) m.dg dh (closed_subgroup L)
  have he : MeasurePreserving (coordinates L) (Measure.pi dy) dh :=
    ⟨(coordinates L).continuous.measurable,rfl⟩
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  have : SigmaFinite dh := (coordinates L).toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have hp := (MeasurePreserving.id S.base).prod he
  have h := S.preserving.comp hp
  refine ⟨S.sectionAt,S.base,S.measurable,S.projects,S.finite,?_⟩
  exact h

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
