import Langlands.BaseChange.Unitary.SimilitudeDatumEquiv
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization

/-! # Satake transforms under coordinate isomorphisms -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
open Langlands.Shimura Langlands.HarmonicAnalysis Langlands.QuotientIntegration MeasureTheory Topology
namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeCoordinateEquiv

private theorem preserving {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    (e : G ≃ₜ* H) {μ : Measure G} {ν : Measure H} [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {J : Set G} {K : Set H} (hK : MeasurableSet K) (hμ : μ J = 1) (hν : ν K = 1)
    (he : ∀ x, e x ∈ K ↔ x ∈ J) : MeasurePreserving e μ ν := by
  refine ⟨e.continuous.measurable, Eq.symm ?_⟩
  apply KottwitzLocal.eq_map_symm_of_measure_eq_one e.symm ν μ K hK hν
  exact (congrArg μ (Set.ext he)).trans hμ

variable {S T : Type*} [CommRing S] [CommRing T] [TopologicalSpace S] [TopologicalSpace T]
    {n : ℕ} {C : SimilitudeModel S n} {E : SimilitudeModel T n}
    (e : SimilitudeCoordinateEquiv C E)

def torus : C.T ≃ₜ* E.T := subgroupContinuousMulEquiv e.group C.T E.T e.mem_T

def radical : C.N ≃ₜ* E.N := subgroupContinuousMulEquiv e.group C.N E.N e.mem_N

theorem torus_val (t : C.T) : (e.torus t).val = e.group t.val := rfl

theorem radical_val (u : C.N) : (e.radical u).val = e.group u.val := rfl

def pullback (f : SchwartzBruhat E.G) : SchwartzBruhat C.G :=
  Hecke.TestFunction.pullback e.group.toHomeomorph f

theorem pullback_apply (f : SchwartzBruhat E.G) (g : C.G) : e.pullback f g = f (e.group g) := rfl


private theorem closedT (M : SimilitudeModel S n) : IsClosed (M.T : Set M.G) :=
  ((GeneralLinear.BlockShape.singletons n).isClosed_leviSubgroup M.M).preimage M.continuous_linearMatrix

private theorem closedN (M : SimilitudeModel S n) : IsClosed (M.N : Set M.G) :=
  GeneralLinear.UpperUnipotent.isClosed.preimage M.continuous_linearMatrix

variable [IsTopologicalRing S] [T2Space S] [IsTopologicalRing T] [T2Space T] [NeZero n]

theorem haar : MeasurePreserving e.group C.normalizedHaar E.normalizedHaar := by
  have : C.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  have : E.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  exact preserving e.group E.K.openSubgroup.isOpen.measurableSet C.normalizedHaar_K
    E.normalizedHaar_K e.mem_K

theorem torus_haar : MeasurePreserving e.torus C.torusHaar E.torusHaar := by
  let : LocallyCompactSpace C.T := (closedT C).locallyCompactSpace
  let : LocallyCompactSpace E.T := (closedT E).locallyCompactSpace
  have : SecondCountableTopology E.T := IsEmbedding.subtypeVal.secondCountableTopology
  have : C.torusHaar.IsHaarMeasure := by unfold SimilitudeModel.torusHaar; infer_instance
  have : E.torusHaar.IsHaarMeasure := by unfold SimilitudeModel.torusHaar; infer_instance
  exact preserving e.torus E.torusLevel.openSubgroup.isOpen.measurableSet C.torusHaar_level
    E.torusHaar_level (fun t => e.mem_K t.val)

theorem radical_haar : MeasurePreserving e.radical C.radicalHaar E.radicalHaar := by
  let : LocallyCompactSpace C.N := (closedN C).locallyCompactSpace
  let : LocallyCompactSpace E.N := (closedN E).locallyCompactSpace
  have : SecondCountableTopology E.N := IsEmbedding.subtypeVal.secondCountableTopology
  have : C.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  have : E.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  exact preserving e.radical E.radicalLevel.openSubgroup.isOpen.measurableSet C.radicalHaar_level
    E.radicalHaar_level (fun t => e.mem_K t.val)

theorem modulus (t : C.T) : E.borelModulus (e.torus t) = C.borelModulus t := by
  let : LocallyCompactSpace C.N := (closedN C).locallyCompactSpace
  let : LocallyCompactSpace E.N := (closedN E).locallyCompactSpace
  have h : e.radical.symm.trans ((C.torusConj t).trans e.radical) = E.torusConj (e.torus t) := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    change e.group (t.val * (e.radical.symm u).val * t.val⁻¹) =
      e.group t.val * u.val * (e.group t.val)⁻¹
    rw [map_mul, map_mul, map_inv, ← e.radical_val, e.radical.apply_symm_apply]
  unfold SimilitudeModel.borelModulus
  rw [← h, mulEquivHaarChar_conj]

theorem spherical {f : SchwartzBruhat E.G}
    (hf : f ∈ Hecke.TestFunction.biInvariant E.K.subgroup E.K.subgroup) :
    e.pullback f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup := by
  constructor
  · intro k x
    rw [pullback_apply, pullback_apply, map_mul]
    exact hf.1 ⟨_, (e.mem_K _).mpr k.property⟩ _
  · intro k x
    rw [pullback_apply, pullback_apply, map_mul]
    exact hf.2 ⟨_, (e.mem_K _).mpr k.property⟩ _

theorem satake (f : SchwartzBruhat E.G) (χ : C.T →* ℂˣ) (ψ : E.T →* ℂˣ)
    (h : ∀ t, ψ (e.torus t) = χ t) :
    C.satakeTransform (e.pullback f) χ = E.satakeTransform f ψ := by
  unfold SimilitudeModel.satakeTransform
  rw [← e.torus_haar.integral_comp e.torus.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [h, e.modulus]
  rw [← e.radical_haar.integral_comp e.radical.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp only [pullback_apply, map_mul, torus_val, radical_val]

end SimilitudeCoordinateEquiv

namespace SimilitudeDatumEquiv
variable {F K : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} {E : UnramifiedSimilitudeDatum K n}
    (e : SimilitudeDatumEquiv D E)

theorem torusNorm (t : D.upper.T) :
    E.torusNorm (e.upper.torus t) = e.base.torus (D.torusNorm t) := by
  apply Subtype.ext
  apply E.isClosedEmbedding_baseChange.injective
  rw [E.baseChange_torusNorm, e.base.torus_val, ← e.baseChange, D.baseChange_torusNorm,
    e.norm, e.upper.torus_val]

/-- The character on the original torus corresponding to a character on the copied torus. -/
def character (χ : D.base.UnramifiedCharacter) : E.base.UnramifiedCharacter :=
  ⟨χ.val.comp e.base.torus.symm.toMulEquiv.toMonoidHom, fun t ht => by
    apply χ.property (e.base.torus.symm t)
    apply (e.base.mem_K _).mp
    change (e.base.torus (e.base.torus.symm t)).val ∈ E.base.K.subgroup
    rw [e.base.torus.apply_symm_apply]
    exact ht⟩

theorem character_apply (χ : D.base.UnramifiedCharacter) (t : D.base.T) :
    (e.character χ).val (e.base.torus t) = χ.val t :=
  congrArg χ.val (e.base.torus.symm_apply_apply _)

theorem normPair {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G}
    (h : IsNormPair E f φ) : IsNormPair D (e.base.pullback f) (e.upper.pullback φ) := by
  refine ⟨e.base.spherical h.1, e.upper.spherical h.2.1, fun χ => ?_⟩
  rw [e.base.satake f χ.val _ (e.character_apply χ), h.2.2 (e.character χ)]
  symm
  apply e.upper.satake
  intro t
  rw [MonoidHom.comp_apply, e.torusNorm, e.character_apply]
  rfl

end SimilitudeDatumEquiv
end Langlands.BaseChange.Unitary
