import Langlands.Stabilization.Local.WeightedReal.PaleyWienerAssembly
import Langlands.Stabilization.Local.WeightedReal.PaleyWienerLiftProof
import Langlands.Endoscopy.Archimedean.EllipticCoordinatesProof
import Langlands.Endoscopy.Archimedean.PaleyWienerEstimateProof

/-! # Continuity and Weyl symmetry from unitary values -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

private theorem entire_row {E : Type*} (P : Data E) (g : P.Space) (e : E) :
    Differentiable ℂ (P.read g e) := by
  obtain ⟨r, hr⟩ := g.property
  exact (P.readStage_full (r := r) ⟨_, hr⟩).1 e

/-- Restriction to imaginary twists determines every entire row in the product. -/
theorem axisValues_injective {L : Type*} {I : L → Type*} (P : ∀ a, Data (I a)) :
    Function.Injective (axisValues P) := by
  intro g h eq
  funext a
  apply Subtype.ext
  funext e
  exact entire_ext_imaginary (entire_row (P a) (g a) e) (entire_row (P a) (h a) e)
    fun t => congrFun eq ⟨a, e, t⟩

/-- A lift of prescribed values satisfying the Weyl row identities is invariant. -/
theorem AxisSymmetry.fixed_of_values {L : Type*} {I : L → Type*} {P : ∀ a, Data (I a)}
    {W : Type*} [Group W] {ρ : W →* (Levi.Families P ≃L[ℂ] Levi.Families P)}
    {U : Type*} {v : U → AxisPoint P → ℂ} (h : AxisSymmetry P ρ v)
    {g : Levi.Families P} {f : U} (hg : axisValues P g = v f) : g ∈ Levi.fixed P ρ := by
  intro σ
  apply axisValues_injective
  funext y
  obtain ⟨c, hc, hv⟩ := h σ y
  rw [hc, hg, ← hv]

/-- Combine the lifts for all Levis on one support space. -/
private theorem lift_product {L : Type*} {I : L → Type*} (P : ∀ a, Data (I a))
    {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    (v : U → AxisPoint P → ℂ)
    (h : ∀ a, ∃ (r : Radius) (F : U →ₗ[ℂ] (P a).Family), EllipticEstimates (P a) r F ∧
      ∀ f e (t : imaginary ((P a).dim e)), F f e t = v f ⟨a, e, t⟩) :
    ∃ T : U →ₗ[ℂ] Levi.Families P, Continuous T ∧ ∀ f, axisValues P (T f) = v f := by
  have hT (a : L) : ∃ T : U →ₗ[ℂ] (P a).Space, Continuous T ∧
      ∀ f e (t : imaginary ((P a).dim e)), (P a).read (T f) e t = v f ⟨a, e, t⟩ := by
    obtain ⟨r, F, hF, he⟩ := h a
    obtain ⟨S, hS, hs⟩ := hF.lift_stage imaginaryAxisBound
    refine ⟨((P a).incl r).comp S, ((P a).continuous_incl r).comp hS, ?_⟩
    intro f e t
    exact (congrFun (congrFun (LinearMap.congr_fun hs f) e) t).trans (he f e t)
  choose T hc he using hT
  refine ⟨LinearMap.pi T, continuous_pi fun a => hc a, ?_⟩
  intro f
  funext y
  exact he y.1 f y.2.1 y.2.2

section Glue

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

/-- An injective coordinate map forces the lifts on all compact supports to agree. -/
private theorem glue_tests {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y]
    [IsScalarTower ℝ ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {Z : Type*} (A : Y → Z) (hinj : Function.Injective A)
    (v : ManifoldTestFunction 𝓘(ℝ, V) X → Z) :
    letI := testTopology V X
    (∀ K : Set X, IsCompact K → ∃ S : testsOn V K →ₗ[ℂ] Y,
      Continuous S ∧ ∀ f, A (S f) = v f.val) →
    ∃ T : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] Y, Continuous T ∧ ∀ f, A (T f) = v f := by
  let := testTopology V X
  intro h
  have hex (f : ManifoldTestFunction 𝓘(ℝ, V) X) : ∃ y : Y, A y = v f := by
    obtain ⟨S, _, hS⟩ := h (tsupport f.val) f.property.2
    exact ⟨_, hS ⟨f, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩⟩
  choose T hT using hex
  have loc (K : Set X) (hK : IsCompact K) : ∃ S : testsOn V K →ₗ[ℂ] Y,
      Continuous S ∧ ∀ f, T f.val = S f := by
    obtain ⟨S, hc, he⟩ := h K hK
    exact ⟨S, hc, fun f => hinj ((hT f.val).trans (he f).symm)⟩
  let B : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] Y :=
    { toFun := T
      map_add' := by
        intro f g
        let K := tsupport f.val ∪ tsupport g.val
        obtain ⟨S, _, he⟩ := loc K (f.property.2.union g.property.2)
        let p : testsOn V K :=
          ⟨f, fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (.inl h)⟩
        let q : testsOn V K :=
          ⟨g, fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)⟩
        exact (he (p + q)).trans ((map_add S p q).trans (congrArg₂ (· + ·) (he p) (he q)).symm)
      map_smul' := by
        intro c f
        obtain ⟨S, _, he⟩ := loc (tsupport f.val) f.property.2
        let p : testsOn V (tsupport f.val) :=
          ⟨f, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
        exact (he (c • p)).trans ((map_smul S c p).trans (congrArg (c • ·) (he p)).symm) }
  refine ⟨B, continuous_of_continuous_testsOn V B ?_, hT⟩
  intro K hK
  obtain ⟨S, hc, he⟩ := loc K hK
  have eq : B.comp (testsOn V K).subtype = S := LinearMap.ext he
  rwa [eq]

end Glue

/-- Assemble the continuous lift into Weyl invariants from the estimates on each support. -/
theorem paleyWienerAssembly : PaleyWienerAssemblyStatement := by
  intro L I P W _ ρ V _ _ _ X _ _ _ _ v
  let := testTopology V X
  have : IsTopologicalAddGroup (ManifoldTestFunction 𝓘(ℝ, V) X) :=
    isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht
  have : ContinuousSMul ℝ (Levi.Families P) := IsScalarTower.continuousSMul ℂ
  intro h hs
  obtain ⟨T, hc, he⟩ := glue_tests V (axisValues P) (axisValues_injective P) v
    (fun K hK => lift_product P (U := ↥(testsOn V K)) (fun f => v f.val) (h K hK))
  have hfix (f) := hs.fixed_of_values (he f)
  let B : ManifoldTestFunction 𝓘(ℝ, V) X →L[ℂ] ↥(Levi.fixed P ρ) :=
    ⟨T.codRestrict (Levi.fixed P ρ) hfix, hc.subtype_mk hfix⟩
  refine ⟨B, he, ?_⟩
  intro S hS
  apply ContinuousLinearMap.ext
  intro f
  exact Subtype.ext (axisValues_injective P ((hS f).trans (he f).symm))

end Langlands.Stabilization.Local.WeightedReal
