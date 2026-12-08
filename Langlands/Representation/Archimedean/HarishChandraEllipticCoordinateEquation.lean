import Langlands.Analysis.CoordinateScalarOperatorTests
import Langlands.Representation.Archimedean.HarishChandraAdjointEnvelopingCenter
import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution
import Langlands.Representation.Archimedean.HarishChandraEllipticCoordinateOperator

/-! # The weak equation in smooth coordinates -/

noncomputable section

open Function Langlands.Algebra Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
  Langlands.HarmonicAnalysis Module Set
open scoped ContDiff Distributions Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "order" => (Nat.factorial (finrank ℝ 𝔤) * 2)

/-- Every element of the enveloping algebra acts locally on manifold tests. -/
theorem tsupport_leftRegularTestEnvelopingAction_subset (z : 𝔘) (f : ManifoldTestFunction I G) :
    tsupport (leftRegularTestEnvelopingAction I z f : G → ℂ) ⊆ tsupport (f : G → ℂ) := by
  let ρ := leftRegularTestEnvelopingAction (G := G) I
  have hscalar (a : ℂ) (u : ManifoldTestFunction I G) :
      tsupport ((a • u : ManifoldTestFunction I G) : G → ℂ) ⊆ tsupport (u : G → ℂ) :=
    tsupport_smul_subset_right (fun _ : G ↦ a) (u : G → ℂ)
  have hadd (a b : 𝔘) (u : ManifoldTestFunction I G)
      (ha : tsupport (ρ a u : G → ℂ) ⊆ tsupport (u : G → ℂ))
      (hb : tsupport (ρ b u : G → ℂ) ⊆ tsupport (u : G → ℂ)) :
      tsupport (ρ (a + b) u : G → ℂ) ⊆ tsupport (u : G → ℂ) := by
    rw [map_add, LinearMap.add_apply]
    exact (tsupport_add (ρ a u : G → ℂ) (ρ b u : G → ℂ)).trans (union_subset ha hb)
  have hgen (X : 𝔤ℂ) : ∀ u : ManifoldTestFunction I G,
      tsupport (ρ (UniversalEnvelopingAlgebra.ι ℂ X) u : G → ℂ) ⊆ tsupport (u : G → ℂ) := by
    induction X using TensorProduct.inductionOn with
    | tmul a X =>
      intro u
      change tsupport (leftRegularTestEnvelopingAction I
        (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) u : G → ℂ) ⊆ tsupport (u : G → ℂ)
      rw [leftRegularTestEnvelopingAction_ι_tmul]
      exact (hscalar _ _).trans (tsupport_leftRegularDirectionalValue_subset I X _)
    | add X Y hX hY =>
      intro u
      rw [map_add]
      exact hadd _ _ u (hX u) (hY u)
  have hm : z ∈ Algebra.adjoin ℂ (range (UniversalEnvelopingAlgebra.ι ℂ : 𝔤ℂ → 𝔘)) := by
    rw [LieCasimir.enveloping_adjoin_range]
    trivial
  change tsupport (ρ z f : G → ℂ) ⊆ tsupport (f : G → ℂ)
  revert f
  induction hm using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨X, rfl⟩ := ha
    exact hgen X
  | algebraMap a =>
    intro u
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact hscalar a u
  | add a b _ _ ha hb =>
    intro u
    exact hadd a b u (ha u) (hb u)
  | mul a b _ _ ha hb =>
    intro u
    rw [map_mul, Module.End.mul_apply]
    exact (ha _).trans (hb u)

variable [T2Space G] {d : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin d)

private theorem ofLocalCoordinates_coordinateOperator
    (x : G) (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hx : e.target ⊆ (extChartAt I x).source)
    (hG : IsHarishChandraClass (G := G) I) (f : 𝓓(localCoordinateDomain I x e, ℂ)) :
    ofLocalCoordinates I x e hs ((harishChandraCoordinateOperator (d := d) I e hG).testAction
      (fun k w ↦ (contDiffOn_harishChandraCoordinateOperator I e he hs hG k w).mono
        (fun _ hp ↦ hp.1)) f) =
      leftRegularTestEnvelopingAction I (harishChandraSymmetrizedPolynomial I hG)
        (ofLocalCoordinates I x e hs f) := by
  let u := ofLocalCoordinates I x e hs f
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ e.target
  · have hp : e.symm g ∈ e.source := e.map_target hg
    have hlocal : ((u : G → ℂ) ∘ e) =ᶠ[𝓝 (e.symm g)] (f : F → ℂ) := by
      filter_upwards [e.open_source.mem_nhds hp] with p hp'
      change (ofLocalCoordinates I x e hs f : G → ℂ) (e p) = f p
      rw [ofLocalCoordinates_apply_of_mem I x e hx hs f (e.map_source hp'), e.left_inv hp']
    rw [ofLocalCoordinates_apply_of_mem I x e hx hs _ hg, CoordinateScalarOperator.testAction_apply,
      ← CoordinateScalarOperator.action_congr_of_eventuallyEq _ hlocal,
      harishChandraCoordinateOperator_action I e he hs hG u hp, e.right_inv hg]
  · rw [ofLocalCoordinates_apply_of_notMem I x e hs _ hg]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨p, hp, rfl⟩ := tsupport_ofLocalCoordinates_subset I x e hx hs f
      (tsupport_leftRegularTestEnvelopingAction_subset I _ u h)
    exact hg (e.map_source (f.tsupport_subset hp).1)

/-- The completed chart operator acting on local tests. -/
def harishChandraEllipticCoordinateTestAction (x : G) (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hG : IsHarishChandraClass (G := G) I) (c : ℂ)
    (f : 𝓓(localCoordinateDomain I x e, ℂ)) : 𝓓(localCoordinateDomain I x e, ℂ) :=
  (harishChandraEllipticCoordinateOperator (d := d) I e hG c).testAction
    (fun k w ↦ (contDiffOn_harishChandraEllipticCoordinateOperator I e he hs hG c k w).mono
      (fun _ hp ↦ hp.1)) f

/-- The chart transport of an invariant eigendistribution annihilates the completed
coordinate operator on tests, with the scalar from its central eigen-equation. -/
theorem IsHarishChandraInvariantEigendistribution.exists_ellipticCoordinateTestAction_eq_zero
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}
    (hD : IsHarishChandraInvariantEigendistribution I D) (x : G) (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hx : e.target ⊆ (extChartAt I x).source) (hG : IsHarishChandraClass (G := G) I) :
    ∃ c : ℂ, ∀ f : 𝓓(localCoordinateDomain I x e, ℂ),
      hD.1.1.localCoordinatesCLM I x e hs
        (harishChandraEllipticCoordinateTestAction (d := d) I x e he hs hG c f) = 0 := by
  have hcen := Subalgebra.mem_center_iff.mp (harishChandraSymmetrizedPolynomial_mem_center I hG)
  obtain ⟨c, hc⟩ := hD.2 (harishChandraSymmetrizedPolynomial I hG) (fun a ↦ (hcen a).symm)
  refine ⟨c, fun f ↦ ?_⟩
  let Ω := localCoordinateDomain I x e
  let T := hD.1.1.localCoordinatesCLM I x e hs
  let f₀ : 𝓓(Ω, ℂ) := (harishChandraCoordinateOperator (d := d) I e hG).testAction
    (fun k w ↦ (contDiffOn_harishChandraCoordinateOperator I e he hs hG k w).mono
      (fun _ hp ↦ hp.1)) f
  have hV (i : Fin (finrank ℝ 𝔤)) : ContDiffOn ℝ ∞ (coordinateConjugationField I e ((𝔟) i)) Ω :=
    (contDiffOn_coordinateConjugationField I e he hs ((𝔟) i)).mono (fun _ hp ↦ hp.1)
  let B (i : Fin (finrank ℝ 𝔤)) : 𝓓(Ω, ℂ) → 𝓓(Ω, ℂ) :=
    smoothVectorFieldDerivativeTest (hV i)
  have htest : harishChandraEllipticCoordinateTestAction (d := d) I x e he hs hG c f =
      f₀ + (∑ i, (B i)^[order] f) - c • f := by
    apply TestFunction.ext
    intro p
    by_cases hp : p ∈ Ω
    · simp only [harishChandraEllipticCoordinateTestAction, CoordinateScalarOperator.testAction_apply,
        FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, f₀]
      rw [harishChandraEllipticCoordinateOperator_action]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ coordinateConjugationPowerOperator_action I e
        ((𝔟) i) order (hV i) f hp
    · exact (TestFunction.zero_on_compl _ hp).trans (TestFunction.zero_on_compl _ hp).symm
  have hcentral : T f₀ = c * T f := by
    simp only [T, f₀, IsDistribution.localCoordinatesCLM_apply]
    rw [ofLocalCoordinates_coordinateOperator I x e he hs hx hG f, hc]
  have hAnn (i : Fin (finrank ℝ 𝔤)) : T ((B i)^[order] f) = 0 := by
    have horder : 0 < order := Nat.mul_pos (Nat.factorial_pos _) (by decide)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero horder.ne'
    rw [hm, Function.iterate_succ_apply']
    exact hD.1.eval_coordinateConjugationField_eq_zero I e he hs x hx ((𝔟) i) ((B i)^[m] f)
  change T (harishChandraEllipticCoordinateTestAction (d := d) I x e he hs hG c f) = 0
  simp only [htest, map_sub, map_add, map_sum, map_smul, hcentral, hAnn, Finset.sum_const_zero,
    add_zero, smul_eq_mul, sub_self]

end Langlands.Archimedean
