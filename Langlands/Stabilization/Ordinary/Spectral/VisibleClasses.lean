import Langlands.Stabilization.Ordinary.Spectral.SupportCoordinates
import Langlands.TraceFormula.Ordinary.FiniteProfiles
import Langlands.Analysis.TraceClassIdealProof

/-! # Pointwise finiteness of ordinary characters from compact profiles -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported Classical

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe u v w

variable {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [MeasurableMul H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] (f : C_c(H, ℂ)) (s : Set (UnitaryClass.{u,v} H))

namespace TraceTerm

variable (D : TraceTerm.{u,v} H)

/-- The isotypic parts in the selection which give nonzero irreducible
character values on this test. -/
def visibleParts : Set D.Part :=
  {i | D.classOf i ∈ s ∧ (D.classOf i).character μ f ≠ 0}

private theorem vector_of_visible (i : D.Part) (hi : i ∈ D.visibleParts μ f s) :
    ∃ y : translateSpace D.ρ (selectedSpan (D.parts s)) f,
      y.val ≠ 0 ∧ y.val ∈ i.val := by
  let M := D.model i
  have hn : M.integrated μ f ≠ 0 := by
    intro h
    apply hi.2
    have ht : IsTraceClass (M.integrated μ f) := by rw [h]; exact isTraceClass_zero
    exact (UnitaryClass.character_ofModel M μ f ht).2.trans (by rw [h, operatorTrace_zero])
  obtain ⟨x, hx⟩ : ∃ x, M.integrated μ f x ≠ 0 := by
    by_contra! hz
    exact hn (ContinuousLinearMap.ext hz)
  let y := M.integrated μ f x
  have hp : y.val ∈ i.val := by
    rw [← D.part_model i]
    exact le_isotypicPart M.isometry M.P.irreducible y.property
  have hs : i.val ≤ selectedSpan (D.parts s) :=
    (le_iSup (fun j : D.parts s => j.val.val) ⟨i, hi.1⟩).trans
      (Submodule.le_topologicalClosure _)
  refine ⟨⟨y.val, hs hp, ?_⟩, fun h => hx (Subtype.ext h), hp⟩
  have he : y.val = ∫ g, f g • M.ρ g x.val ∂μ := by
    dsimp only [y]
    rw [M.integrated_apply]
    exact (M.P.space.subtypeₗᵢ.integral_comp_comm (μ := μ) (fun g => f g • M.act g x)).symm
  intro n c k hk
  rw [he]
  exact action_relations M.ρ M.isometry μ (fun x => (M.continuous x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) x.val n c k hk

theorem finite_visibleParts
    (h : FiniteDimensional ℂ (translateSpace D.ρ (selectedSpan (D.parts s)) f)) :
    (D.visibleParts μ f s).Finite := by
  choose y hn hy using fun i : D.visibleParts μ f s => D.vector_of_visible μ f s i i.property
  have hli : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp (translateSpace D.ρ (selectedSpan (D.parts s)) f).subtype
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hn
    intro i j hij
    exact Submodule.isOrtho_iff_inner_eq.mp
      (D.pairwise (fun h => hij (Subtype.ext h))) _ (hy i) _ (hy j)
  letI := h
  letI := hli.finite_of_isNoetherian
  exact Set.toFinite _

end TraceTerm

theorem TraceFamily.finite_visible (D : TraceFamily.{u,v,w} H)
    (h : ∀ i, FiniteDimensional ℂ
      (translateSpace (D.term i).ρ (selectedSpan ((D.term i).parts s)) f)) :
    {π ∈ D.support s | π.character μ f ≠ 0}.Finite := by
  refine (Set.finite_iUnion (fun i => ((D.term i).finite_visibleParts μ f s (h i)).image
    (D.term i).classOf)).subset ?_
  rintro π ⟨⟨hp, hc⟩, hn⟩
  obtain ⟨i, _, j, rfl⟩ := D.occurs hc
  exact Set.mem_iUnion.mpr ⟨i, j, ⟨hp, hn⟩, rfl⟩

end Langlands.TraceFormula.Ordinary

open Langlands.Global Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Site

open AdelicDiscrete

universe w
variable {F : Type} [Field F] [NumberField F] (X : Site.{w} F) {t : ℝ}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

theorem locallyFinite_of_profiles {α : Type*} (e : α ↪ X.data.Support t)
    (h : ∀ i, (X.data.component i).FiniteProfiles t) : X.LocallyFinite e := by
  intro x
  have hf (i : X.S.G.Index) :
      {π : (X.data.component i).support t |
        X.supportForm (t := t) ⟨i, π⟩ x ≠ 0}.Finite := by
    let D := X.data.component i
    let g := sectionMap X.data i (x i)
    have hs := D.data.family.finite_visible D.dg g.val (D.data.atRadius t)
      (fun j => (D.data.family.term j).finite_translateSpace _ _ _ (h i j) g)
    refine (hs.preimage (f := fun π : D.support t => π.val) Subtype.val_injective.injOn).subset ?_
    exact fun π hp => ⟨π.property.1, hp⟩
  have ht := Set.finite_iUnion fun i => (hf i).image
    (fun π => (⟨i, π⟩ : X.data.Support t))
  refine (ht.preimage_embedding e).subset ?_
  intro a ha
  exact Set.mem_iUnion.mpr ⟨(e a).1, (e a).2, ha, rfl⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Site
