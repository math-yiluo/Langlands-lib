import Langlands.AbelianScheme.ComplexExponentialTopology
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.Geometry.Manifold.ComplexLieGroupExponential
import Langlands.GroupScheme.SmoothPointLieGroup
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Complex exponentials of individual complex abelian schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Geometry.Manifold Langlands.CommutativeAlgebra.PointDerivation
open Langlands.Scheme.SectionPoint

attribute [local instance] complexPointTopology rationalSchemeTopology

variable (A : AbelianScheme ComplexBase)

theorem complexLocalValue_eq (p : ComplexPoints A) (U : A.X.left.Opens) (a : Γ(A.X.left, U)) :
    complexLocalValue A p U a = localValue A.X U a p.toMul := by
  by_cases hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U
  · rw [localValue_of_mem a hp]
    unfold complexLocalValue
    exact dite_eq_left hp
  · rw [localValue_of_notMem a hp]
    unfold complexLocalValue
    exact dite_eq_right hp

/-- The identity point of a complex abelian scheme has closed image. -/
theorem isClosed_one :
    IsClosed ({(1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ)} :
      Set A.X.left) :=
  (pointEquivClosedPoint A.X.hom ⟨(1 : GroupScheme.rationalPoints A.toGrp).left,
    Over.w (1 : GroupScheme.rationalPoints A.toGrp)⟩).2

set_option maxRecDepth 20000 in
/-- An exponential obtained from the analytic Lie group structure, with its analytic data. -/
theorem exists_analyticExponential :
    ∃ (E : ComplexExponential A) (hg : SmoothOfRelativeDimension E.dimension A.X.hom),
      (letI := smoothSchemePointCharts hg;
        ContMDiff 𝓘(ℂ, Fin E.dimension → ℂ) 𝓘(ℂ, Fin E.dimension → ℂ) ω
          (fun x => (E.exp x).toMul)) ∧
      (letI := smoothSchemePointCharts hg;
        HasFDerivAt (chartAt (Fin E.dimension → ℂ) (1 : GroupScheme.rationalPoints A.toGrp) ∘
          fun x => (E.exp x).toMul) (ContinuousLinearMap.id ℂ _) 0) := by
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  letI := smoothSchemePointCharts hg
  haveI : IsCommMonObj A.toGrp.X := inferInstanceAs (IsCommMonObj A.X)
  haveI : LieGroup 𝓘(ℂ, Fin g → ℂ) ω (GroupScheme.rationalPoints A.toGrp) :=
    GroupScheme.smoothPointLieGroup A.toGrp hg
  haveI := complexPoints_isTopologicalAddGroup A
  haveI := complexPoints_compactSpace A
  obtain ⟨f, hfan, hfd, e, he0, hfe⟩ :=
    exists_complexLieGroupExponential (H := GroupScheme.rationalPoints A.toGrp) (d := g)
  let exp : (Fin g → ℂ) →+ ComplexPoints A := MonoidHom.toAdditiveRight f
  have hfe' : (exp : (Fin g → ℂ) → ComplexPoints A) =ᶠ[𝓝 0] e := hfe
  obtain ⟨hcont, hopen⟩ := continuous_isOpenMap_of_eventuallyEq exp e he0 hfe'
  have hsurj : Function.Surjective exp :=
    surjective_of_open_range_of_divisible exp hopen
      (fun n hn => complexPoints_surjective_nsmul A hn)
  have hquot : IsQuotientMap exp := hopen.isQuotientMap hcont hsurj
  haveI hdisc := discreteTopology_ker_of_eventuallyEq exp e he0 hfe'
  haveI hfull := isZLattice_ker_of_isQuotientMap exp hquot
  -- Tangent comparison.
  let cv : (Fin g → ℂ) → GroupScheme.rationalPoints A.toGrp := fun x => f (Multiplicative.ofAdd x)
  have hcv : ContMDiffAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) ω cv 0 := hfan 0
  have hcv1 : cv 0 = 1 := map_one f
  let D := curveDerivationMap hg hcv hcv1
  have hL : HasMFDerivAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) cv 0 (ContinuousLinearMap.id ℂ _) := by
    refine hasMFDerivAt_iff_chart.mpr ⟨hcv.continuousAt, ?_⟩
    rw [hcv1]
    exact hfd
  have hinj : Function.Injective D :=
    curveDerivationMap_injective hg hcv hcv1 hL Function.injective_id
  haveI := finiteDimensional_derivations hg (1 : GroupScheme.rationalPoints A.toGrp)
  have hrank : Module.finrank ℂ (Fin g → ℂ) = Module.finrank ℂ
      (derivations (baseMap A.X.hom (1 : GroupScheme.rationalPoints A.toGrp).left
        (Langlands.AlgebraicGeometry.Picard.basePoint (k := ℂ)))
        (Langlands.AlgebraicGeometry.Picard.pointEval A.X
          (1 : GroupScheme.rationalPoints A.toGrp))) := by
    rw [Module.finrank_fin_fun,
      finrank_derivations hg (1 : GroupScheme.rationalPoints A.toGrp) (isClosed_one A)]
  have hbij : Function.Bijective D :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩
  let T := Langlands.AlgebraicGeometry.Picard.tangentDerivationsLinearEquiv A.X
    (1 : GroupScheme.rationalPoints A.toGrp)
  let coords : (Fin g → ℂ) ≃ₗ[ℂ] ComplexLie A := (LinearEquiv.ofBijective D hbij).trans T.symm
  have hcoords : ∀ (v : Fin g → ℂ) (U : A.X.left.Opens)
      (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U)
      (a : Γ(A.X.left, U)),
      complexTangentValue A (coords v) U hu a =
        fderiv ℂ (fun y => localValue A.X U a (cv y)) 0 v := by
    intro v U hu a
    rw [← curveDerivationMap_germ hg hcv hcv1 v hu a]
    have h1 : T (coords v) = D v := by
      simp only [coords, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
      exact T.apply_symm_apply (D v)
    unfold complexTangentValue
    dsimp only
    rw [Langlands.AlgebraicGeometry.Picard.tangentSpaceAtPointDerivationEquiv,
      LinearEquiv.trans_apply]
    erw [h1]
    rfl
  refine ⟨{
    dimension := g
    coordinates := coords
    exp := exp
    quotient := hquot
    analyticAt := ?_
    derivative := ?_ }, hg, ?_, ?_⟩
  · intro x U a hx
    have h := (contMDiffAt_of_pointEval hg U a (localValue A.X U a)
      (fun p hp => localValue_of_mem a hp) (cv x) hx).comp x (hfan x)
    have h' : ContDiffAt ℂ ω (fun y => localValue A.X U a (cv y)) x :=
      contMDiffAt_iff_contDiffAt.mp h
    simp only [complexLocalValue_eq]
    exact h'.analyticAt
  · intro v U a hu
    rw [hcoords]
    simp only [complexLocalValue_eq]
    have hd := (differentiableAt_localValue hg hcv a (by rw [hcv1]; exact hu)).hasFDerivAt
    have hs : HasDerivAt (fun z : ℂ => z • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_id' (x := (0 : ℂ))).smul_const v
    rw [one_smul] at hs
    exact HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hd hs (zero_smul ℂ v).symm
  · exact hfan
  · exact hfd

/-- The chosen complex exponential of a complex abelian scheme. -/
def analyticExponential : ComplexExponential A :=
  (exists_analyticExponential A).choose

theorem analyticExponential_dimension :
    SmoothOfRelativeDimension (analyticExponential A).dimension A.X.hom :=
  (exists_analyticExponential A).choose_spec.choose

theorem analyticExponential_contMDiff :
    letI := smoothSchemePointCharts (analyticExponential_dimension A);
    ContMDiff 𝓘(ℂ, Fin (analyticExponential A).dimension → ℂ)
      𝓘(ℂ, Fin (analyticExponential A).dimension → ℂ) ω
        (fun x => ((analyticExponential A).exp x).toMul) :=
  (exists_analyticExponential A).choose_spec.choose_spec.1

theorem analyticExponential_hasFDerivAt :
    letI := smoothSchemePointCharts (analyticExponential_dimension A);
    HasFDerivAt (chartAt (Fin (analyticExponential A).dimension → ℂ)
      (1 : GroupScheme.rationalPoints A.toGrp) ∘ fun x => ((analyticExponential A).exp x).toMul)
        (ContinuousLinearMap.id ℂ _) 0 :=
  (exists_analyticExponential A).choose_spec.choose_spec.2

end Langlands.AbelianScheme
