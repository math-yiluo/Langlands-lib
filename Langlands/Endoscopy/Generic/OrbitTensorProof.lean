import Langlands.Endoscopy.Generic.OrbitTensor
import Langlands.Analysis.Local.QuotientProductCompatibility
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Normalization of a product orbital term -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ActionOrbital QuotientIntegration MulAction
open HarmonicAnalysis.Distribution.TensorProductProof

universe g h

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem onOrbit {Y : Type} [MulAction G Y] (x : Y) (f : Y → ℂ)
    (q : LeftQuotient (stabilizer G x)) : orbitFunction G x f q = f (orbitFunction G x id q) := by
  induction q using Quotient.inductionOn with
  | h g => rfl

private theorem subgroupMeasure {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (A : OrbitTerm μ Y) :
    letI := A.space
    letI := A.borel
    ∃ (d : Measure (stabilizer G A.x)) (_ : d.IsHaarMeasure) (_ : d.IsMulRightInvariant),
      IsCompatible (stabilizer G A.x) μ d A.ν := by
  let := A.space
  let := A.borel
  let m : MeasurableSpace (stabilizer G A.x) := inferInstance
  have em : m = borel _ := BorelSpace.measurable_eq
  obtain ⟨m', h, _, d, hd, hi, hc⟩ := A.compatible
  have eq : m' = m := h.measurable_eq.trans em.symm
  subst m'
  exact ⟨d, hd, hi, hc⟩

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

private theorem quotientPair (A : Subgroup G) (B : Subgroup H) (S : Subgroup (G × H))
    (hS : S = A.prod B) (hA : IsClosed (A : Set G)) (hB : IsClosed (B : Set H))
    [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
    [MeasurableSpace (LeftQuotient B)] [BorelSpace (LeftQuotient B)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    (d : Measure A) [d.IsHaarMeasure] [d.IsMulRightInvariant]
    (d' : Measure B) [d'.IsHaarMeasure] [d'.IsMulRightInvariant]
    (ρ₁ : Measure (LeftQuotient A)) (ρ₂ : Measure (LeftQuotient B))
    (h : IsCompatible A μ d ρ₁) (h' : IsCompatible B ν d' ρ₂) :
    ∃ e : LeftQuotient S ≃ₜ LeftQuotient A × LeftQuotient B,
      (∀ x : G × H, e (Quotient.mk _ x) = (Quotient.mk _ x.1, Quotient.mk _ x.2)) ∧
      ∃ (w : Measure S) (_ : w.IsHaarMeasure) (_ : w.IsMulRightInvariant),
        IsCompatible S (μ.prod ν) w ((ρ₁.prod ρ₂).map e.symm) := by
  subst S
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact ⟨leftQuotientProdHomeomorph A B, leftQuotientProdHomeomorph_mk A B,
    prodSubgroupMeasure A B d d', inferInstance, inferInstance,
    prodQuotientMeasure_isCompatible A B hA hB μ ν d d' ρ₁ ρ₂ h h'⟩
end

set_option maxHeartbeats 650000 in
/-- On quotient representatives, the orbital map is the pair of orbital maps. -/
theorem orbitTensor : OrbitTensorStatement.{g,h} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ H _ _ _ _ _ _ _ _ ν _ _ Y Z _ _ _ _ _ _ _ _
    _ _ _ _ _ act A B
  let := A.space
  let := A.borel
  let := B.space
  let := B.borel
  let S := stabilizer (G × H) (A.x, B.x)
  let P := stabilizer G A.x
  let Q := stabilizer H B.x
  have hS : S = P.prod Q := by
    ext g
    change g • (A.x, B.x) = (A.x, B.x) ↔ g.1 • A.x = A.x ∧ g.2 • B.x = B.x
    rw [act, Prod.mk.injEq]
  have hp : IsClosed (P : Set G) := isClosed_eq (continuous_id.smul (continuous_const (y := A.x)))
    (continuous_const (y := A.x))
  have hq : IsClosed (Q : Set H) := isClosed_eq (continuous_id.smul (continuous_const (y := B.x)))
    (continuous_const (y := B.x))
  obtain ⟨d, _, _, ha⟩ := subgroupMeasure A
  obtain ⟨d', _, _, hb⟩ := subgroupMeasure B
  let : MeasurableSpace (LeftQuotient S) := borel _
  let : BorelSpace (LeftQuotient S) := ⟨rfl⟩
  obtain ⟨e, he, w, hw, hw', hc⟩ := quotientPair P Q S hS hp hq d d' A.ν B.ν ha hb
  let : A.ν.Regular := ha.regular
  let : B.ν.Regular := hb.regular
  let : LocallyCompactSpace (LeftQuotient P) := leftQuotient_locallyCompactSpace P
  let : LocallyCompactSpace (LeftQuotient Q) := leftQuotient_locallyCompactSpace Q
  let : SecondCountableTopology (LeftQuotient P) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap P)
  let : SecondCountableTopology (LeftQuotient Q) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap Q)
  have pair (q : LeftQuotient P × LeftQuotient Q) :
      orbitFunction (G × H) (A.x, B.x) id (e.symm q) =
        (orbitFunction G A.x id q.1, orbitFunction H B.x id q.2) := by
    obtain ⟨q,rfl⟩ := e.surjective q
    induction q using Quotient.inductionOn with
    | h g => rw [e.symm_apply_apply, he]; exact act g⁻¹ (A.x, B.x)
  have pull (f : SchwartzBruhat Y) (g : SchwartzBruhat Z) :
      (orbitFunction (G × H) (A.x, B.x) (SchwartzBruhat.tensor f g)) ∘ e.symm =
        fun q => orbitFunction G A.x f q.1 * orbitFunction H B.x g q.2 := by
    funext q
    simp only [Function.comp_apply, onOrbit, pair]
    rfl
  let ρ₀ := (A.ν.prod B.ν).map e.symm
  have hi (φ : SchwartzBruhat (Y × Z)) :
      Integrable (orbitFunction (G × H) (A.x, B.x) φ) ρ₀ := by
    apply (integrable_map_equiv e.symm.toMeasurableEquiv _).mpr
    obtain ⟨n, f, g, rfl⟩ := exists_eq_sum_tensor φ
    have eq : (orbitFunction (G × H) (A.x, B.x) (∑ j, SchwartzBruhat.tensor (f j) (g j) : SchwartzBruhat (Y × Z))) ∘
        e.symm = ∑ j, (orbitFunction (G × H) (A.x, B.x) (SchwartzBruhat.tensor (f j) (g j))) ∘
          e.symm := by
      funext q
      simp only [Finset.sum_apply, Function.comp_apply, onOrbit, Submodule.coe_sum]
    change Integrable (_ ∘ e.symm) (A.ν.prod B.ν)
    rw [eq]
    refine integrable_finsetSum' _ fun j _ => ?_
    · rw [pull]
      exact (A.integrable (f j)).mul_prod (B.integrable (g j))
  let T : OrbitTerm (μ.prod ν) (Y × Z) :=
    ⟨(A.x, B.x), A.weight * B.weight, inferInstance, inferInstance, ρ₀,
      ⟨inferInstance, inferInstance, inferInstance, w, hw, hw', hc⟩, hi⟩
  refine ⟨T, rfl, rfl, ?_, ?_⟩
  · apply LinearMap.ext
    intro φ
    obtain ⟨n, f, g, rfl⟩ := exists_eq_sum_tensor φ
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Distribution.tensor_apply_tensor]
    change (∫ q, orbitFunction (G × H) (A.x, B.x) (SchwartzBruhat.tensor (f j) (g j)) q ∂ρ₀) = _
    rw [show ρ₀ = (A.ν.prod B.ν).map e.symm.toMeasurableEquiv from rfl,
      integral_map_equiv]
    exact (congrArg (fun F => ∫ q, F q ∂A.ν.prod B.ν) (pull (f j) (g j))).trans
      (integral_prod_mul (orbitFunction G A.x (f j)) (orbitFunction H B.x (g j)))
  · intro U V
    change (A.ν.prod B.ν).map e.symm.toMeasurableEquiv
      (orbitFunction (G × H) (A.x,B.x) id ⁻¹' (U ×ˢ V)) = _
    rw [MeasurableEquiv.map_apply]
    have eq : e.symm.toMeasurableEquiv ⁻¹' (orbitFunction (G × H) (A.x,B.x) id ⁻¹' (U ×ˢ V)) =
        (orbitFunction G A.x id ⁻¹' U) ×ˢ (orbitFunction H B.x id ⁻¹' V) := by
      ext q
      change orbitFunction (G × H) (A.x,B.x) id (e.symm q) ∈ U ×ˢ V ↔ _
      rw [pair]
      rfl
    rw [eq, Measure.prod_prod]
    rfl

end Langlands.Endoscopy.Generic
