import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.MeasureTheory.Group.Measure

/-! # Topology and Haar measure for closed matrix actions -/

namespace Langlands.Endoscopy.Generic.AdjointTopology
open HarmonicAnalysis MeasureTheory MulAction

private theorem right {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (he : H = ⊤)
    (h : ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
      (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant)
    (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  subst H
  let T := (⊤ : Subgroup G)
  let e : G ≃ₜ* T := {
    Subgroup.topEquiv.symm with
    continuous_toFun := continuous_id.subtype_mk _
    continuous_invFun := continuous_subtype_val }
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : LocallyCompactSpace T := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : (μ.map e).IsMulRightInvariant := h (μ.map e)
  refine ⟨fun g => ?_⟩
  have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  apply emb.map_injective
  have he' : e ∘ (· * g) = (· * e g) ∘ e := funext fun x => map_mul e x g
  rw [Measure.map_map emb.measurable (measurable_mul_const g), he',
    ← Measure.map_map (measurable_mul_const _) emb.measurable,
    map_mul_right_eq_self]

/-- A closed subgroup of the units of a finite dimensional algebra over a nonarchimedean local
field, acting by conjugation on a subspace, is locally compact and second countable, acts
continuously and `F`-linearly, and is unimodular when the stabilizer of zero is. -/
theorem properties (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
    (G : Subgroup Aˣ) (V : Submodule F A) [MulAction G V]
    (closed : IsClosed (G : Set Aˣ))
    (act : ∀ (g : G) (x : V), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (stab : ∀ [LocallyCompactSpace G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G],
      let H := stabilizer G (0 : V)
      ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
        (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant) :
    LocallyCompactSpace G ∧ SecondCountableTopology G ∧ IsModuleTopology F V ∧
    ContinuousSMul G V ∧ SMulCommClass G F V ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure],
      dg.IsMulRightInvariant := by
  let : T2Space F := t2Space_of_finiteDimensional F F
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hu := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hu.locallyCompactSpace
  let : LocallyCompactSpace G := closed.locallyCompactSpace
  let : SecondCountableTopology G := (hu.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal (p := fun x : Aˣ => x ∈ G))).isInducing.secondCountableTopology
  refine ⟨inferInstance,inferInstance,isModuleTopology_submodule V,⟨?_⟩,⟨?_⟩,?_⟩
  · apply continuous_induced_rng.2
    change Continuous (fun p : G × V => (p.1 • p.2).val)
    simp only [act]
    have hc : Continuous fun g : G => g.val.val :=
      Units.continuous_val.comp continuous_subtype_val
    exact ((hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (hc.comp continuous_fst.inv)
  · intro g c y
    exact Subtype.ext (by
      simp only [act, Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc])
  · intro _ _ dg _
    have he : stabilizer G (0 : V) = ⊤ := by
      apply eq_top_iff.mpr
      intro g _
      exact Subtype.ext (by simp [act])
    exact right _ he stab dg

end Langlands.Endoscopy.Generic.AdjointTopology
