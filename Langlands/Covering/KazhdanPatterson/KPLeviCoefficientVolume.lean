import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientCentralizer
import Langlands.Covering.KazhdanPatterson.KPTraceCentralizerProjection
import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Comparison of volume terms for semisimple Levi coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration Global
open GeneralLinear (BlockShape)
attribute [local instance] trivialCoefficientAction

section Volumes
variable {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
  [IsTopologicalGroup G] [IsTopologicalGroup D]
  (p : G →* D) (Γ : Subgroup G) (Δ : Subgroup D) (S : Subgroup G) (T : Subgroup D)

/-- The two numbers are finite quotient volumes obtained from measures on
subgroups related by pushforward and counting measures on rational points. -/
def KPVolumePair (a b : ℂ) : Prop :=
  ∃ (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : MeasurableSpace T) (_ : BorelSpace T)
    (_ : MeasurableSpace (LeftQuotient (Γ.subgroupOf S))) (_ : BorelSpace (LeftQuotient (Γ.subgroupOf S)))
    (_ : MeasurableSpace (LeftQuotient (Δ.subgroupOf T))) (_ : BorelSpace (LeftQuotient (Δ.subgroupOf T)))
    (hle : S ≤ T.comap p) (mS : Measure S) (mT : Measure T)
    (vS : Measure (LeftQuotient (Γ.subgroupOf S))) (vT : Measure (LeftQuotient (Δ.subgroupOf T))),
    mS.map (kpTraceSubgroupProjection p S T hle) = mT ∧
    IsCompatible (Γ.subgroupOf S) mS Measure.count vS ∧
    IsCompatible (Δ.subgroupOf T) mT Measure.count vT ∧
    IsFiniteMeasure vS ∧ IsFiniteMeasure vT ∧
    a = ((vS Set.univ).toReal : ℂ) ∧ b = ((vT Set.univ).toReal : ℂ)

theorem KPVolumePair.eq [LocallyCompactSpace D]
    [T2Space D] [DiscreteTopology Γ] [DiscreteTopology Δ] {a b : ℂ}
    (h : KPVolumePair p Γ Δ S T a b) (hinj : Set.InjOn p Γ) (hmap : (Γ ⊓ S).map p = Δ ⊓ T)
    (hp : IsProperMap p) (hS : IsClosed (S : Set G)) (hT : IsClosed (T : Set D)) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, hle, _, _, _, _, hμ, hs, ht, _, _, rfl, rfl⟩ := h
  rw [kpTrace_centralizer_covolume p S T hle Γ Δ hinj hmap hp hS hT hμ hs ht]

end Volumes

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ}
local notation "R" => AdelicGL.rational K r
local notation "Δ" => MonoidHom.range R

private theorem discrete_diagonal : DiscreteTopology Δ := by
  let e (x : Δ) (i j : Fin r) : principalAdeles K :=
    ⟨x.val.val i j, by
      obtain ⟨g, hg⟩ := x.property
      rw [← hg]
      exact ⟨g.val i j, rfl⟩⟩
  let : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have he : Continuous e := continuous_pi fun i => continuous_pi fun j =>
    Continuous.subtype_mk ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j) _
  exact DiscreteTopology.of_continuous_injective he fun x y h =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j)))

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "Γ" => C.rationalLift.range
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- Finite volume terms for the actual norm-one centralizers in the comparison. -/
def CoefficientVolumes (B : BlockShape r) (x : B.Levi K) (a b : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  letI := C.datum.adelic_isTopologicalGroup C.levels
  KPVolumePair P Γ Δ (C.coefficientCentralizer B (x ^ n)) (kpLeviCoefficientCentralizer B x) b a

theorem coefficientVolumes_eq (B : BlockShape r) (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi K} (hx : KPPrimaryLevi B x) {a b : ℂ} (h : C.CoefficientVolumes B x a b) :
    a = b := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  obtain ⟨ht,hl,_,_⟩ := kpTrace_adelic_topology K r
  have hp := kpNumberFieldAdelicProjection_isProperMap C.datum C.levels C.proj
  have hinj : Set.InjOn P Γ := by
    rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩ he
    rw [hρ, hρ] at he
    exact congrArg C.rationalLift (AdelicGL.rational_injective K r he)
  let : DiscreteTopology Δ := discrete_diagonal
  let e (x : Γ) : Δ := ⟨P x.val, by
    obtain ⟨g, hg⟩ := x.property
    exact ⟨g, by rw [← hg, hρ]⟩⟩
  have he : Continuous e := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  let : DiscreteTopology Γ := DiscreteTopology.of_continuous_injective he fun x y hxy =>
    Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
  have hT := kpLeviCoefficientCentralizer_closed B x
  have hS : IsClosed (C.coefficientCentralizer B (x ^ n) : Set C.datum.cocycle.Extension) := by
    rw [C.coefficientCentralizer_pow B hr h1 hx]
    exact hT.preimage hp.continuous
  exact (KPVolumePair.eq P Γ Δ _ _ h hinj (C.coefficientCentralizer_rational_map B hr h1 hx)
    hp hS hT).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
