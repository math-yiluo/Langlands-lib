import Langlands.Endoscopy.GeometricTransfer.ArchStableOrbits

/-! # Geometric distributions on an archimedean auxiliary extension -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open SimultaneousTransfer Langlands.GroupScheme Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w z
variable {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- Finite rational orbit support measured after projection to the given chart. -/
def projectedGeom (A : ArchOrbital.{v,w,z}) (θ : H ≅ H) (π : A.X → rationalPoints H) :
    Submodule ℂ (A.Q →L[ℂ] ℂ) :=
  A.geometric (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x (π y)})

theorem finiteOrbits_stableUnion (hH : IsConnectedReductive H)
    (hθ : FiniteGeometricOuterOrder θ) {B : Set (rationalPoints H)} (hB : B.Finite)
    (hs : ∀ b ∈ B, TwistedSemisimple θ b) :
    FiniteOrbits (rationalTwist θ) (overSemisimple θ (⋃ b ∈ B, stableClassInChart θ b)) := by
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty, overSemisimple_empty]
    exact ⟨∅, finite_empty, fun _ hy => False.elim hy⟩
  | @insert b B _ _ ih =>
    rw [biUnion_insert, overSemisimple_union]
    exact (stableChartRepresentatives hH hθ b (hs b (mem_insert _ _))).finiteOrbits.union
      (ih fun c hc => hs c (mem_insert_of_mem _ hc))

/-- Projected finite orbit support is equivalent to support over finitely many
stable semisimple classes in the chart downstairs. -/
theorem mem_projectedGeom_iff (A : ArchOrbital.{v,w,z}) (π : A.X → rationalPoints H)
    (hH : IsConnectedReductive H) (hθ : FiniteGeometricOuterOrder θ) (d : A.Q →L[ℂ] ℂ) :
    d ∈ projectedGeom A θ π ↔ ∃ B : Set (rationalPoints H), B.Finite ∧
      (∀ b ∈ B, TwistedSemisimple θ b) ∧
      d ∈ A.supported (π ⁻¹' overSemisimple θ (⋃ b ∈ B, stableClassInChart θ b)) := by
  constructor
  · rintro ⟨R, hR, hd⟩
    refine ⟨jordanBase hH θ '' R, hR.image _, ?_, A.supported_mono ?_ hd⟩
    · rintro _ ⟨x, _, rfl⟩
      exact (jordanBase_spec hH θ x).1
    · rw [overSemisimple_eq_preimage hH]
      intro y hy
      obtain ⟨x, hx, g, _, hg⟩ := mem_iUnion₂.mp hy
      rw [mem_preimage, mem_preimage]
      refine mem_iUnion₂.mpr ⟨jordanBase hH θ x, mem_image_of_mem _ hx,
        (jordanBase_spec hH θ (π y)).1, stable_chart_of_conj ?_⟩
      rw [← hg, jordanBase_conj]
      exact ⟨g, trivial, rfl⟩
  · rintro ⟨B, hB, hs, hd⟩
    obtain ⟨R, hR, hc⟩ := finiteOrbits_stableUnion hH hθ hB hs
    refine ⟨R, hR, A.supported_mono ?_ hd⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hc (π y) hy
    exact mem_iUnion₂.mpr ⟨x, hx, hxy⟩

variable [IsAffine H.X.left] [IsAffineHom H.X.hom] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- Geometric functionals on the auxiliary invariant quotient. -/
abbrev auxiliaryGeom : Submodule ℂ ((upstairs S W k).Q →L[ℂ] ℂ) :=
  projectedGeom (upstairs S W k) θ E.project

/-- Geometric functionals on the auxiliary stable quotient. -/
abbrev stableGeom : Submodule ℂ (SI S W k T →L[ℂ] ℂ) :=
  projectedGeom (stableSpace S W k T) θ E.project

/-- The subspace cut out by the vanishing criterion for stable distributions. -/
def stablePart : Submodule ℂ (auxiliaryGeom S W k) where
  carrier := {d | ∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
    d.val ((upstairs S W k).proj f) = 0}
  zero_mem' _ _ := rfl
  add_mem' {d e} hd he f hf := by
    change d.val _ + e.val _ = 0
    rw [hd f hf, he f hf, add_zero]
  smul_mem' z d hd f hf := by
    change z • d.val _ = 0
    rw [hd f hf, smul_zero]

/-- Pullback through the stable quotient preserves the finite orbit cover. -/
def forgetStableGeom : stableGeom S W k T →ₗ[ℂ] auxiliaryGeom S W k where
  toFun d := ⟨d.val.comp (stabilize S W k T), by
    obtain ⟨R, hR, hd⟩ := d.property
    exact ⟨R, hR, fun f hf => hd f hf⟩⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

theorem forgetStableGeom_injective : Function.Injective (forgetStableGeom S W k T) := by
  intro d e he
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := stabilize_surjective S W k T y
  exact DFunLike.congr_fun (congrArg Subtype.val he) x

theorem range_forgetStableGeom : LinearMap.range (forgetStableGeom S W k T) =
    stablePart S W k T := by
  ext d
  change (∃ e, forgetStableGeom S W k T e = d) ↔ _
  obtain ⟨R, hR, hd⟩ := d.property
  let X := ⋃ x ∈ R, {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)}
  let δ : (upstairs S W k).supported X := ⟨d.val, hd⟩
  constructor
  · rintro ⟨e, he⟩
    subst d
    intro f hf
    change e.val ((stableSpace S W k T).proj f) = 0
    have h : (stableSpace S W k T).proj f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.mem_iInf _).mpr hf)
    rw [h, map_zero]
  · intro he
    obtain ⟨ε, hε, -⟩ := (supported_stable_iff S W k T X δ).mp he
    exact ⟨⟨ε.val, R, hR, ε.property⟩, Subtype.ext hε⟩

/-- Geometric functionals on the stable quotient are exactly the stable
geometric functionals on the invariant quotient. -/
def stableGeomEquiv : stableGeom S W k T ≃ₗ[ℂ] stablePart S W k T :=
  (LinearEquiv.ofInjective (forgetStableGeom S W k T) (forgetStableGeom_injective S W k T)).trans
    (LinearEquiv.ofEq _ _ (range_forgetStableGeom S W k T))

@[simp] theorem stableGeomEquiv_apply (d : stableGeom S W k T) :
    (stableGeomEquiv S W k T d).val.val = d.val.comp (stabilize S W k T) := rfl

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
