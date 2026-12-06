import Langlands.AbelianScheme.ComplexAppellHumbertPositiveTheta
import Langlands.AbelianScheme.ComplexAppellHumbertProjectiveCoordinates
import Langlands.AbelianScheme.ComplexTorusVarietyReduction
import Langlands.AbelianScheme.ComplexUniformizationComparison
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapReduction
import Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOneAmpleProof
import Langlands.Analysis.SeveralComplex.HolomorphicAnalyticProof

/-! # The ample Appell–Humbert multiple from Chow's theorem -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Topology Filter
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints
open Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.Analysis.SeveralComplex

attribute [local instance] rationalSchemeTopology

namespace ComplexExponential

open ComplexTorusQuotient
attribute [local instance] complexPointTopology

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A)

private theorem exp_toMul_eq_iff (z w : Fin u.dimension → ℂ) :
    (u.exp z).toMul = (u.exp w).toMul ↔ z - w ∈ u.periodLattice := by
  rw [Additive.toMul.injective.eq_iff]
  change u.exp z = u.exp w ↔ u.exp (z - w) = 0
  rw [map_sub, sub_eq_zero]

/-- The bijection from the period torus to the complex points induced by the supplied
exponential. -/
def torusPoint : Torus u.periodLattice → RationalPoint ℂ A.X :=
  ComplexTorusQuotient.lift u.periodLattice (fun z => (u.exp z).toMul)
    (fun z w h => (u.exp_toMul_eq_iff z w).2 h)

@[simp]
theorem torusPoint_proj (z : Fin u.dimension → ℂ) :
    u.torusPoint (proj u.periodLattice z) = (u.exp z).toMul := rfl

theorem bijective_torusPoint : Function.Bijective u.torusPoint := by
  constructor
  · intro p q hpq
    obtain ⟨z, rfl⟩ := proj_surjective u.periodLattice p
    obtain ⟨w, rfl⟩ := proj_surjective u.periodLattice q
    exact (proj_eq_iff u.periodLattice z w).2 ((u.exp_toMul_eq_iff z w).1 hpq)
  · intro p
    obtain ⟨z, hz⟩ := u.quotient.surjective (Additive.ofMul p)
    exact ⟨proj u.periodLattice z, congrArg Additive.toMul hz⟩

private theorem contMDiff_exp_toMul :
    letI := smoothSchemePointCharts (analyticExponential_dimension A)
    ContMDiff 𝓘(ℂ, Fin u.dimension → ℂ) 𝓘(ℂ, Fin (analyticExponential A).dimension → ℂ) ω
      (fun z => (u.exp z).toMul) := by
  let := smoothSchemePointCharts (analyticExponential_dimension A)
  let E := analyticExponential A
  let e := E.uniformizationEquiv u.exp u.quotient.continuous (u.analyticAt 0)
    (Λ := u.periodLattice) (fun _ => Iff.rfl) u.quotient.surjective
  have he (z : Fin u.dimension → ℂ) : E.exp (e z) = u.exp z :=
    E.exp_uniformizationEquiv u.exp u.quotient.continuous (u.analyticAt 0)
      (fun _ => Iff.rfl) u.quotient.surjective z
  have h := (analyticExponential_contMDiff A).comp e.toContinuousLinearEquiv.contDiff.contMDiff
  convert h using 1
  exact funext fun z => congrArg Additive.toMul (he z).symm

theorem contMDiff_torusPoint :
    letI := smoothSchemePointCharts (analyticExponential_dimension A)
    ContMDiff 𝓘(ℂ, Fin u.dimension → ℂ) 𝓘(ℂ, Fin (analyticExponential A).dimension → ℂ) ω
      u.torusPoint := by
  let := smoothSchemePointCharts (analyticExponential_dimension A)
  intro q
  obtain ⟨z, rfl⟩ := proj_surjective u.periodLattice q
  exact Langlands.Geometry.Manifold.contMDiffAt_of_comp_localDiffeomorph
    (proj u.periodLattice) u.torusPoint z (isLocalDiffeomorph_proj u.periodLattice z)
    (u.contMDiff_exp_toMul z)

end ComplexExponential

/-- Algebraize a graph parametrized by a compact analytic manifold. The first map is
bijective and the second map supplies the injectivity and immersion of the graph. -/
private theorem exists_hom_of_parametrized_graph (hChow : CompactImmersionZariskiClosedStatement)
    {X Y : Over (Spec (CommRingCat.of ℂ))} [IsProper X.hom] [IsProper Y.hom]
    {g N : ℕ} (hX : SmoothOfRelativeDimension g X.hom)
    (hY : SmoothOfRelativeDimension N Y.hom)
    {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]
    (e : M → RationalPoint ℂ X) (ψ : M → RationalPoint ℂ Y)
    (he : letI := smoothSchemePointCharts hX
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin g → ℂ) ω e)
    (hψ : letI := smoothSchemePointCharts hY
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω ψ)
    (hebij : Function.Bijective e) (hψinj : Function.Injective ψ)
    (hψimm : letI := smoothSchemePointCharts hY
      ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ψ x)) :
    ∃ f : X ⟶ Y, (∀ x, e x ≫ f = ψ x) ∧
      Function.Injective (fun p : RationalPoint ℂ X => p ≫ f) := by
  have hXY := smoothOfRelativeDimension_tensor hX hY
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hY
  let := smoothSchemePointCharts hXY
  have := smoothSchemePointIsManifold hY
  have := smoothSchemePointIsManifold hXY
  have : IsProper (X ⊗ Y).hom := isProper_tensor_hom (X := X) (Y := Y)
  have : Smooth X.hom := @SmoothOfRelativeDimension.smooth g _ _ X.hom hX
  let graph (x : M) : RationalPoint ℂ (X ⊗ Y) := lift (e x) (ψ x)
  have hpair : ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin g → ℂ).prod 𝓘(ℂ, Fin N → ℂ)) ω
      (fun x => (e x, ψ x)) := he.prodMk hψ
  have hgraph := (contMDiff_rationalPointPair hX hY).comp hpair
  change ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (g + N) → ℂ) ω graph at hgraph
  have hsnd : ContMDiff 𝓘(ℂ, Fin (g + N) → ℂ) 𝓘(ℂ, Fin N → ℂ) ω
      (fun q : RationalPoint ℂ (X ⊗ Y) => q ≫ snd X Y) :=
    contMDiff_rationalSchemePointsMap hXY hY (snd X Y)
  have hcomp : (fun q : RationalPoint ℂ (X ⊗ Y) => q ≫ snd X Y) ∘ graph = ψ :=
    funext fun x => lift_snd _ _
  have hgraphInj : Function.Injective graph := by
    intro p q hpq
    apply hψinj
    calc
      ψ p = graph p ≫ snd X Y := (congrFun hcomp p).symm
      _ = graph q ≫ snd X Y := congrArg (· ≫ snd X Y) hpq
      _ = ψ q := congrFun hcomp q
  have hgraphImm (x : M) : Function.Injective
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (g + N) → ℂ) graph x) := by
    intro v w hvw
    apply hψimm x
    have hd := mfderiv_comp_apply x (hsnd.mdifferentiableAt (by simp))
      (hgraph.mdifferentiableAt (by simp))
    rw [hcomp] at hd
    exact (hd v).trans (by rw [hvw]; exact (hd w).symm)
  obtain ⟨C, hC, hCgraph⟩ := hChow (X ⊗ Y) (g + N) hXY inferInstance inferInstance
    d M graph hgraph hgraphInj hgraphImm
  let E := Equiv.ofBijective e hebij
  let φ (p : RationalPoint ℂ X) : RationalPoint ℂ Y := ψ (E.symm p)
  have hpoint (x : M) : φ (e x) = ψ x := by
    change ψ (E.symm (E x)) = ψ x
    rw [Equiv.symm_apply_apply]
  have hg : graph = graphPoint φ ∘ e := by
    funext x
    simp only [Function.comp_apply, graphPoint, hpoint, graph]
  have hrange : Set.range graph = Set.range (graphPoint φ) :=
    (congrArg Set.range hg).trans (hebij.surjective.range_comp (graphPoint φ))
  obtain ⟨f, hf⟩ := Langlands.AlgebraicGeometry.exists_hom_of_isClosed_graph φ C hC fun q =>
    (hCgraph q).trans (by simp only [hrange, Set.mem_range, graphPoint, eq_comm])
  exact ⟨f, fun x => (hf (e x)).trans (hpoint x),
    fun p q hpq => E.symm.injective (hψinj ((hf p).symm.trans (hpq.trans (hf q))))⟩

open ComplexTorusQuotient

/-- Chow's theorem algebraizes the graph of a theta embedding. The resulting morphism
agrees with the given theta coordinates along the supplied exponential and is injective
on complex points. -/
theorem exists_projectiveMorphism_of_theta (hChow : CompactImmersionZariskiClosedStatement)
    {A : AbelianScheme ComplexBase} (u : ComplexExponential A) {N : ℕ}
    (θ : (Fin u.dimension → ℂ) → Fin (N + 1) → ℂ) (hθ : Differentiable ℂ θ)
    (hθ0 : ∀ z, θ z ≠ 0)
    (hθΛ : ∀ z w, (∃ c : ℂ, θ w = c • θ z) ↔ z - w ∈ u.periodLattice)
    (hθimm : ∀ z v (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0) :
    ∃ f : A.X ⟶ projectiveOver N, (∀ z, (u.exp z).toMul ≫ f = projPoint N (θ z)) ∧
      Function.Injective (fun p : RationalPoint ℂ A.X => p ≫ f) := by
  let Λ := u.periodLattice
  have hY : SmoothOfRelativeDimension N (projectiveOver N).hom :=
    smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N
  have : IsProper (projectiveOver N).hom := projectiveSpaceToSpec_isProper ℂ N
  have hwd (z w) (h : z - w ∈ Λ) : projPoint N (θ z) = projPoint N (θ w) :=
    (projPoint_eq_projPoint_iff N (hθ0 z) (hθ0 w)).2 ((hθΛ z w).2 h)
  let ψ := ComplexTorusQuotient.lift Λ (fun z => projPoint N (θ z)) hwd
  have hinj : Function.Injective ψ := by
    intro p q hpq
    obtain ⟨z, rfl⟩ := proj_surjective Λ p
    obtain ⟨w, rfl⟩ := proj_surjective Λ q
    exact (proj_eq_iff Λ z w).2 ((hθΛ z w).1 ((projPoint_eq_projPoint_iff N (hθ0 z) (hθ0 w)).1 hpq))
  have hθa := contDiffAt_of_differentiable holomorphicAnalytic hθ
  obtain ⟨f, hf, hfinj⟩ := exists_hom_of_parametrized_graph hChow (analyticExponential_dimension A)
    hY u.torusPoint ψ u.contMDiff_torusPoint (contMDiff_lift_projPoint Λ θ hθa hθ0 hwd)
    u.bijective_torusPoint hinj (injective_mfderiv_lift_projPoint Λ θ hθa hθ0 hθimm hwd)
  exact ⟨f, fun z => hf (proj Λ z), hfinj⟩

/-- A positive Appell–Humbert form is realized after multiplication by six, using the
algebraicity of the compact immersed graph of the projective theta map. -/
theorem complexAppellHumbertPositiveMultiple_of_compactImmersion
    (hChow : CompactImmersionZariskiClosedStatement) : ComplexAppellHumbertPositiveMultipleStatement := by
  intro A u F hpos
  obtain ⟨N, θ, hθ, hθ0, hθΛ, hθimm, hperiod⟩ := F.exists_appellHumbert_embedding hpos
  obtain ⟨f, hf, hfinj⟩ := exists_projectiveMorphism_of_theta hChow u θ hθ hθ0 hθΛ hθimm
  have : IsProper (projectiveOver N).hom := projectiveSpaceToSpec_isProper ℂ N
  have : IsProper (f.left ≫ (projectiveOver N).hom) := by rw [Over.w]; infer_instance
  have : IsProper f.left := IsProper.of_comp f.left (projectiveOver N).hom
  have : LocallyQuasiFinite f.left := locallyQuasiFinite_of_injective_rationalPoints f hfinj
  have : IsFinite f.left := IsFinite.of_isProper_of_locallyQuasiFinite f.left
  obtain ⟨M, hM, hample⟩ := projectiveSpaceTwistOneAmple ℂ N
  have hTw : (LinearSystem.projectiveCoordinateLineBundle ℂ N).IsAmple :=
    hample.of_iso (eqToIso hM)
  obtain ⟨c, hc⟩ := AppellHumbert.exists_coordinate_pullbackProjectiveTwist f u θ hθ hθ0 hf
    (fun _ => norm_one) hperiod
  exact ⟨6, by decide, AppellHumbert.pullbackProjectiveTwist f,
    hTw.pullback_of_isAffineHom f.left, F.multiple 6, fun _ => 1, c, hc, rfl⟩

end Langlands.AbelianScheme
