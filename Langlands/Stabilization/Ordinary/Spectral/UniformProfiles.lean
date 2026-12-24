import Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
import Langlands.TraceFormula.Ordinary.FiniteProfiles
import Langlands.Analysis.TraceClassIdealProof

/-! # Uniform discrete support for projected tests with a common compact profile -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CompactlySupported Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe u v w

namespace TraceTerm

variable {H : Type u} [Group H] [TopologicalSpace H] (T : TraceTerm.{u,v} H)

/-- Isotypic parts meeting a given vector space nontrivially. -/
def meetingParts (V : Submodule ℂ T.E) : Set T.Part :=
  {i | ∃ y : V, y.val ≠ 0 ∧ y.val ∈ i.val}

theorem finite_meetingParts (V : Submodule ℂ T.E) (h : FiniteDimensional ℂ V) :
    (T.meetingParts V).Finite := by
  choose y hn hy using fun i : T.meetingParts V => i.property
  have hli : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp V.subtype
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hn
    intro i j hij
    exact Submodule.isOrtho_iff_inner_eq.mp
      (T.pairwise (fun h => hij (Subtype.ext h))) _ (hy i) _ (hy j)
  let _ := h
  let _ := hli.finite_of_isNoetherian
  exact Set.toFinite _

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableMul H]
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

theorem mem_meetingParts {s : Set (UnitaryClass.{u,v} H)} {V : Submodule ℂ T.E}
    {f : C_c(H, ℂ)} (hle : translateSpace T.ρ (selectedSpan (T.parts s)) f ≤ V)
    {i : T.Part} (hi : T.classOf i ∈ s) (hne : (T.classOf i).character μ f ≠ 0) :
    i ∈ T.meetingParts V := by
  let M := T.model i
  have hn : M.integrated μ f ≠ 0 := by
    intro h
    apply hne
    have ht : IsTraceClass (M.integrated μ f) := by rw [h]; exact isTraceClass_zero
    exact (UnitaryClass.character_ofModel M μ f ht).2.trans (by rw [h, operatorTrace_zero])
  obtain ⟨x, hx⟩ : ∃ x, M.integrated μ f x ≠ 0 := by
    by_contra! hz
    exact hn (ContinuousLinearMap.ext hz)
  let y := M.integrated μ f x
  have hp : y.val ∈ i.val := by
    rw [← T.part_model i]
    exact le_isotypicPart M.isometry M.P.irreducible y.property
  have hs : i.val ≤ selectedSpan (T.parts s) :=
    (le_iSup (fun j : T.parts s => j.val.val) ⟨i, hi⟩).trans
      (Submodule.le_topologicalClosure _)
  refine ⟨⟨y.val, hle ⟨hs hp, ?_⟩⟩, fun h => hx (Subtype.ext h), hp⟩
  have he : y.val = ∫ g, f g • M.ρ g x.val ∂μ := by
    dsimp only [y]
    rw [M.integrated_apply]
    exact (M.P.space.subtypeₗᵢ.integral_comp_comm (μ := μ) (fun g => f g • M.act g x)).symm
  intro n c k hk
  rw [he]
  exact action_relations M.ρ M.isometry μ (fun x => (M.continuous x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) x.val n c k hk

end TraceTerm

variable {F : Type} [Field F] [NumberField F]

namespace DiscreteComponent

open scoped CategoryTheory.MonObj

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (D : DiscreteComponent.{w} F G)

attribute [local instance] haar measurable borel prob quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

/-- A bound before restriction to the norm-one group and central projection.
The chosen section of the projection need not respect the bound. -/
def HasProfile (b : D.A.D.ordinary.Bound) (x : D.A.project.range) : Prop :=
  ∃ f : D.A.D.ordinary.space, D.A.D.ordinary.HasBound b f.val ∧
    D.A.project (D.A.D.restrict.rangeRestrict f) = x.val

theorem finite_profile_support (t : ℝ) (h : D.FiniteProfiles t) (b : D.A.D.ordinary.Bound) :
    {π : D.support t | ∃ g : D.A.D.normOne, D.HasProfile b (D.A.project.rangeRestrict g) ∧
      π.val.character D.dg g.val ≠ 0}.Finite := by
  let T := D.data.family.term
  let V := fun i => (T i).profileSpace D.data.induction.hG (D.data.atRadius t) D.A.D b
  have hf := Set.finite_iUnion fun i =>
    ((T i).finite_meetingParts (V i) (h i b)).image (T i).classOf
  refine (hf.preimage (f := fun π : D.support t => π.val) Subtype.val_injective.injOn).subset ?_
  rintro π ⟨g, ⟨f, hb, hp⟩, hn⟩
  have he : π.val.character D.dg (D.A.D.restrict f) = π.val.character D.dg g.val :=
    (π.val.character_eq_of_project_eq D.dg _ D.A.central_kernel π.property.2 D.A.dz D.compatible
      ((CentralFibre.project_eq_iff D.A.Z D.A.dz D.A.ζ _ _).mp hp)).1
  have hm := π.property.1
  obtain ⟨i, _, j, hj⟩ := D.data.family.occurs hm.2
  refine Set.mem_iUnion.mpr ⟨i, j, ?_, hj⟩
  apply (T i).mem_meetingParts D.dg
    ((T i).translateSpace_le_profileSpace D.data.induction.hG (D.data.atRadius t) D.A.D b f hb)
  · rw [show (T i).classOf j = π.val from hj]
    exact hm.1
  · rw [show (T i).classOf j = π.val from hj, he]
    exact hn

end DiscreteComponent

end Langlands.TraceFormula.Ordinary

open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Site

open AdelicDiscrete

universe w
variable {F : Type} [Field F] [NumberField F] (X : Site.{w} F) {E : Type*}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

/-- Each component can use its own bound, uniform over the parameter family. -/
def CommonProfiles (a : E → X.Test) : Prop :=
  ∀ i, ∃ b, ∀ f, (X.data.component i).HasProfile b (a f i)

theorem finite_family_support {a : E → X.Test} (ha : X.CommonProfiles a) (t : ℝ)
    (h : ∀ i, (X.data.component i).FiniteProfiles t) :
    {π : X.data.Support t | ∃ f, character X.data (X.data.tag π) (a f) ≠ 0}.Finite := by
  choose b hb using ha
  refine (Set.finite_iUnion fun i =>
    ((X.data.component i).finite_profile_support t (h i) (b i)).image
      (fun π => (⟨i, π⟩ : X.data.Support t))).subset ?_
  rintro ⟨i, π⟩ ⟨f, hf⟩
  have he : (X.data.component i).A.project.rangeRestrict (sectionMap X.data i (a f i)) = a f i :=
    Subtype.ext (project_sectionMap X.data i (a f i))
  exact Set.mem_iUnion.mpr ⟨i, π, ⟨sectionMap X.data i (a f i), he.symm ▸ hb i f, hf⟩, rfl⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Site
