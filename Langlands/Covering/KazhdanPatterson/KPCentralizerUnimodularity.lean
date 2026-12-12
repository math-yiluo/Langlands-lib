import Langlands.Analysis.CompactKernelHaarLpProof
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnits

/-! # Right invariance of Haar measures on lift centralizers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function MeasureTheory MeasureTheory.Measure Set _root_.Topology
open BaseChange NormalizedTwoCocycle.Extension

attribute [local instance] trivialCoefficientAction

section Transfer

variable {H G : Type*}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- An open homomorphism with compact kernel to a unimodular group has
unimodular source. -/
theorem isMulRightInvariant_of_openMap_compact_ker (p : H →* G) (hp : Continuous p)
    (ho : IsOpenMap p) (hk : IsCompact (p.ker : Set H)) (μ : Measure H) [μ.IsHaarMeasure]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] : μ.IsMulRightInvariant := by
  let Γ := p.range
  have hΓ : IsOpen (Γ : Set G) := ho.isOpen_range
  let : LocallyCompactSpace Γ := hΓ.locallyCompactSpace
  let : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  let q : H →ₜ* Γ := ⟨p.rangeRestrict, hp.subtype_mk _⟩
  have hs : Surjective q := p.rangeRestrict_surjective
  have hq : IsOpenMap q := ho.subtype_mk _
  have hker : q.ker = p.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
    rfl
  have hproper := compactKernelProperMap H Γ q hs hq (by rwa [hker])
  let ξ := μ.map q
  let η := ν.comap Γ.subtype
  have hξ : ξ.IsHaarMeasure := Measure.isHaarMeasure_map μ q.toMonoidHom q.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hproper).2
  have hη : η.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) ν
    hΓ.isOpenEmbedding_subtypeVal
  have hηr : η.IsMulRightInvariant := IsMulRightInvariant.comap ν
    hΓ.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hξr : ξ.IsMulRightInvariant := by
    rw [isMulLeftInvariant_eq_smul ξ η]
    infer_instance
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one _ μ
  intro a
  have he : (fun b => b * q a) ∘ q = q ∘ (fun b => b * a) := funext fun b => (map_mul q b a).symm
  have hqm : Measurable (q : H → Γ) := q.continuous.measurable
  have hmap : ξ.map (· * q a) = modularCharacter a • ξ := by
    change (μ.map q).map (· * q a) = _
    rw [Measure.map_map (measurable_mul_const (q a)) hqm, he,
      ← Measure.map_map hqm (measurable_mul_const a)]
    rw [ModularCharacter.map_mul_right_eq_smul, Measure.map_smul _ hqm.aemeasurable]
  rw [map_mul_right_eq_self] at hmap
  calc
    _ = haarScalarFactor (modularCharacter a • ξ) ξ := by
      rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]
    _ = 1 := by simp only [← hmap, haarScalarFactor_self]

end Transfer

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension)

local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "p" => kpCentralizerUnits (F := F) σ s

/-- The coefficient of an element of the kernel of the lift centralizer projection. -/
def kpCentralizerKernelCoefficient (x : (p).ker) : A := x.val.val.left

theorem kpCentralizerKernelCoefficient_injective :
    Injective (kpCentralizerKernelCoefficient (F := F) σ s) := by
  have he (x : (p).ker) : projection σ x.val.val = 1 := by
    rw [← unitsMap_kpCentralizerUnits (F := F), MonoidHom.mem_ker.mp x.property, map_one]
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply NormalizedTwoCocycle.Extension.ext
  · exact h
  · exact (he x).trans (he y).symm

variable [Finite A] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace (Subgroup.centralizer (Singleton.singleton s))]
  [IsTopologicalGroup (Subgroup.centralizer (Singleton.singleton s))]
  [LocallyCompactSpace (Subgroup.centralizer (Singleton.singleton s))]
  [T2Space (Subgroup.centralizer (Singleton.singleton s))]
  [SecondCountableTopology (Subgroup.centralizer (Singleton.singleton s))]
  [MeasurableSpace (Subgroup.centralizer (Singleton.singleton s))]
  [BorelSpace (Subgroup.centralizer (Singleton.singleton s))]

local instance kpCentralizer_fixedRing : IsTopologicalRing S :=
  inferInstanceAs (IsTopologicalRing (S).toSubring)

/-- A lift centralizer in a finite central cover is unimodular when the fixed
unit group is unimodular and the centralizer projection is continuous and open. -/
theorem kpCentralizer_isMulRightInvariant [LocallyCompactSpace Sˣ] [T2Space Sˣ]
    [SecondCountableTopology Sˣ] [MeasurableSpace Sˣ] [BorelSpace Sˣ]
    (hp : Continuous p) (ho : IsOpenMap p) (μ : Measure H) [μ.IsHaarMeasure]
    (ν : Measure Sˣ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] : μ.IsMulRightInvariant := by
  have : Finite (p).ker := Finite.of_injective _
    (kpCentralizerKernelCoefficient_injective (F := F) σ s)
  exact isMulRightInvariant_of_openMap_compact_ker p hp ho (Set.toFinite _).isCompact μ ν

end Langlands.KazhdanPatterson
