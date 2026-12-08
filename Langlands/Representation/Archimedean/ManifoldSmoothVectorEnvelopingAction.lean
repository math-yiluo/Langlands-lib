import Langlands.Algebra.ComplexLieExtension
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.Geometry.Manifold.SmoothGroupLieDifferential
import Langlands.Geometry.Manifold.VectorFieldCommutator
import Langlands.Representation.Archimedean.EnvelopingInduction
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Langlands.Representation.Archimedean.SmoothDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The enveloping algebra on smooth vectors for boundaryless Lie groups -/

noncomputable section

open Function Langlands.Geometry.Manifold
open scoped ContDiff InnerProductSpace Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.SmoothVectorManifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ A H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V →L[ℂ] V))

private theorem directional_coefficient (u : V) {v : V} (hv : IsSmoothVector I π v)
    (X : GroupLieAlgebra I G) :
    groupDirectionalValue I X (fun g => ⟪u, π g v⟫_ℂ) =
      fun g => ⟪u, π g (lieDerivative I π X v)⟫_ℂ := by
  funext g
  let l := (innerSL ℂ u).restrictScalars ℝ
  let f : G → V := fun x => π (g * x) v
  have hf : MDifferentiableAt I 𝓘(ℝ, V) f 1 :=
    (hv.comp (contMDiff_const.mul contMDiff_id)).mdifferentiableAt (by simp)
  change mfderiv I 𝓘(ℝ, ℂ) (l ∘ f) 1 X = l (π g (lieDerivative I π X v))
  rw [mfderiv_comp 1 l.differentiableAt.mdifferentiableAt hf, ContinuousLinearMap.mfderiv_eq]
  change l (mfderiv I 𝓘(ℝ, V) f 1 X) = l (π g (lieDerivative I π X v))
  exact congrArg l (apply_lieDerivative I π g X hv).symm

private theorem covariant_lieDerivative (g : G) (X : GroupLieAlgebra I G) {v : V}
    (hv : IsSmoothVector I π v) :
    π g (lieDerivative I π X v) = lieDerivative I π (groupTangentConjugation I g X) (π g v) := by
  have hgv := isSmoothVector_apply I π hv g
  apply ext_inner_left ℂ
  intro u
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪u, π x v⟫_ℂ) :=
    ((innerSL ℂ u).restrictScalars ℝ).contDiff.contMDiff.comp hv
  have h := groupDirectionalValue_rightTranslation I g X hf 1
  have hFun : (fun x => ⟪u, π (x * g) v⟫_ℂ) = fun x => ⟪u, π x (π g v)⟫_ℂ := by
    simp only [map_mul, mul_apply_eq_comp]
  rw [hFun, directional_coefficient I π u hv, directional_coefficient I π u hgv] at h
  simpa only [one_mul, map_one, one_apply_eq_self] using h

omit [LieGroup I ∞ G] in
private theorem inner_lieDerivative_eq_neg
    (hunit : ∀ g u v, ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (u v : smoothVectors I π) (X : A) :
    ⟪(u : V), lieDerivative I π X v⟫_ℂ = -⟪lieDerivative I π X u, (v : V)⟫_ℂ := by
  let f := orbitMap π (u : V)
  let g := orbitMap π (v : V)
  have hf : MDifferentiableAt I 𝓘(ℝ, V) f 1 := u.property.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, V) g 1 := v.property.mdifferentiableAt (by simp)
  have hpair : HasMFDerivAt I 𝓘(ℝ, V × V) (fun a => (f a, g a)) 1
      ((mfderiv I 𝓘(ℝ, V) f 1).prod (mfderiv I 𝓘(ℝ, V) g 1)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
  have hi : HasMFDerivAt 𝓘(ℝ, V × V) 𝓘(ℝ, ℂ)
      (fun p : V × V => ⟪p.1, p.2⟫_ℂ) (f 1, g 1) (fderivInnerCLM ℂ (f 1, g 1)) :=
    ((isBoundedBilinearMap_inner (𝕜 := ℂ) (E := V)).hasFDerivAt (f 1, g 1)).hasMFDerivAt
  have he : (fun a => ⟪f a, g a⟫_ℂ) = fun _ => ⟪(u : V), (v : V)⟫_ℂ :=
    funext fun a => hunit a u v
  have hd := (hi.comp 1 hpair).mfderiv
  change mfderiv I 𝓘(ℝ, ℂ) (fun a => ⟪f a, g a⟫_ℂ) 1 = _ at hd
  rw [he, mfderiv_const] at hd
  have hs := congrArg (fun D : A →L[ℝ] ℂ => D X) hd.symm
  let df : V := mfderiv I 𝓘(ℝ, V) f 1 X
  let dg : V := mfderiv I 𝓘(ℝ, V) g 1 X
  change ⟪f 1, dg⟫_ℂ + ⟪df, g 1⟫_ℂ = 0 at hs
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [df, dg, f, g, orbitMap, map_one, one_apply_eq_self, lieDerivative] using hs

variable [CompleteSpace A] [I.Boundaryless] [LieGroup I (minSmoothness ℝ 3) G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)

omit [LieGroup I (minSmoothness ℝ 3) G] in
private theorem lieDerivative_bracket (X Y : 𝔤) {v : V} (hv : IsSmoothVector I π v) :
    lieDerivative I π (⁅X, Y⁆ : 𝔤) v =
      lieDerivative I π X (lieDerivative I π Y v) - lieDerivative I π Y (lieDerivative I π X v) := by
  have hY := isSmoothVector_lieDerivative I π Y hv
  have hX := isSmoothVector_lieDerivative I π X hv
  apply ext_inner_left ℂ
  intro u
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪u, π x v⟫_ℂ) :=
    ((innerSL ℂ u).restrictScalars ℝ).contDiff.contMDiff.comp hv
  have hcalc := smoothVectorFieldCommutator_proof (I := I) (M := G)
  have hc := groupDirectionalValue_commutator_of_vectorFieldCommutator I hcalc X Y hf 1
  rw [directional_coefficient I π u hv, directional_coefficient I π u hv,
    directional_coefficient I π u hv, directional_coefficient I π u hY,
    directional_coefficient I π u hX] at hc
  simpa only [map_one, one_apply_eq_self, inner_sub_right] using hc

/-- Differentiation on smooth vectors as a real Lie algebra representation. -/
def lieAction : 𝔤 →ₗ⁅ℝ⁆ Module.End ℂ (smoothVectors I π) where
  toFun := smoothLieDerivative I π
  map_add' X Y := LinearMap.ext fun v => Subtype.ext <|
    map_add (mfderiv I 𝓘(ℝ, V) (orbitMap π (v : V)) 1) X Y
  map_smul' c X := LinearMap.ext fun v => Subtype.ext <|
    map_smul (mfderiv I 𝓘(ℝ, V) (orbitMap π (v : V)) 1) c X
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LieRing.of_associative_ring_bracket]
    exact lieDerivative_bracket I π X Y v.property

/-- The complex enveloping algebra action on the space of smooth vectors. -/
def envelopingAction : 𝔘 →ₐ[ℂ] Module.End ℂ (smoothVectors I π) :=
  Langlands.Algebra.ComplexLieExtension.enveloping (lieAction I π)

theorem envelopingAction_ι_tmul (c : ℂ) (X : 𝔤) (v : smoothVectors I π) :
    (envelopingAction I π (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) v : V) =
      c • lieDerivative I π X v := by
  unfold envelopingAction
  rw [Langlands.Algebra.ComplexLieExtension.enveloping_generator,
    Langlands.Algebra.ComplexLieExtension.lie_tmul]
  rfl

private theorem envelopingAction_algebraMap (c : ℂ) (v : smoothVectors I π) :
    envelopingAction I π (algebraMap ℂ 𝔘 c) v = c • v := by
  rw [AlgHom.commutes]
  rfl

/-- The group acts covariantly with the enveloping algebra action. -/
theorem apply_envelopingAction (g : G) (φ : 𝔘 →ₐ[ℂ] 𝔘)
    (hφ : ∀ (c : ℂ) (X : 𝔤),
      φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X))
    (z : 𝔘) (v : smoothVectors I π) :
    π g (envelopingAction I π z v) =
      envelopingAction I π (φ z) (smoothRepresentation I π g v) := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c =>
    rw [φ.commutes, envelopingAction_algebraMap, envelopingAction_algebraMap]
    simp
  | «ι» Z =>
    revert v
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro v
      rw [hφ, envelopingAction_ι_tmul, envelopingAction_ι_tmul, map_smul,
        covariant_lieDerivative I π g X v.property]
      rfl
    | add Z W hZ hW =>
      intro v
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      rw [hZ, hW]
  | mul Z W hZ hW =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hZ, show smoothRepresentation I π g (envelopingAction I π W v) =
      envelopingAction I π (φ W) (smoothRepresentation I π g v) from Subtype.ext (hW v)]
  | add Z W hZ hW =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    rw [hZ, hW]

/-- For a unitary action each enveloping algebra element admits a formal adjoint
on the smooth vectors. -/
theorem exists_formalAdjoint (hunit : ∀ g u v, ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ) (z : 𝔘) :
    ∃ z' : 𝔘, ∀ v w : smoothVectors I π,
      ⟪(envelopingAction I π z v : V), (w : V)⟫_ℂ =
        ⟪(v : V), (envelopingAction I π z' w : V)⟫_ℂ := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    refine ⟨algebraMap ℂ 𝔘 ((starRingEnd ℂ) c), fun v w => ?_⟩
    rw [envelopingAction_algebraMap, envelopingAction_algebraMap]
    simp [inner_smul_left, inner_smul_right]
  | «ι» Z =>
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      refine ⟨UniversalEnvelopingAlgebra.ι ℂ ((-(starRingEnd ℂ) c) ⊗ₜ[ℝ] X), fun v w => ?_⟩
      rw [envelopingAction_ι_tmul, envelopingAction_ι_tmul, inner_smul_left, inner_smul_right,
        inner_lieDerivative_eq_neg I π hunit v w X]
      simp
    | add Z W hZ hW =>
      obtain ⟨z', hz'⟩ := hZ
      obtain ⟨w', hw'⟩ := hW
      refine ⟨z' + w', fun v w => ?_⟩
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left,
        inner_add_right, hz', hw']
  | mul Z W hZ hW =>
    obtain ⟨z', hz'⟩ := hZ
    obtain ⟨w', hw'⟩ := hW
    refine ⟨w' * z', fun v w => ?_⟩
    simp only [map_mul, Module.End.mul_apply]
    rw [hz', hw']
  | add Z W hZ hW =>
    obtain ⟨z', hz'⟩ := hZ
    obtain ⟨w', hw'⟩ := hW
    refine ⟨z' + w', fun v w => ?_⟩
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left,
      inner_add_right, hz', hw']

/-- An enveloping element fixed by adjoint transport acts by a scalar on the
smooth vectors of a topologically irreducible unitary representation. -/
theorem exists_smul_of_adjointInvariant [CompleteSpace V]
    (hunit : ∀ g u v, ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    (z : 𝔘) (hz : ∀ g : G, ∃ φ : 𝔘 →ₐ[ℂ] 𝔘,
      (∀ (c : ℂ) (X : 𝔤), φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X)) ∧ φ z = z) :
    ∃ c : ℂ, ∀ v : smoothVectors I π, (envelopingAction I π z v : V) = c • (v : V) := by
  by_cases hne : smoothVectors I π = ⊥
  · refine ⟨0, fun v => ?_⟩
    have hv : (v : V) = 0 := by
      have h : (v : V) ∈ (⊥ : Submodule ℂ V) :=
        (SetLike.ext_iff.mp hne (v : V)).mp v.property
      simpa using h
    have hzero : v = 0 := Subtype.ext hv
    simp [hzero]
  obtain ⟨z', hadj⟩ := exists_formalAdjoint I π hunit z
  refine FormalAdjointCommutant.exists_eq_smul_of_formalAdjoint_commute π hunit hirr
    (smoothVectors I π) (fun g _ hv => isSmoothVector_apply I π hv g) hne
    (envelopingAction I π z) (envelopingAction I π z') hadj ?_
  intro g v
  obtain ⟨φ, hφ, hφz⟩ := hz g
  have h := apply_envelopingAction I π g φ hφ z v
  rw [hφz] at h
  exact h.symm

end Langlands.Archimedean.SmoothVectorManifold
