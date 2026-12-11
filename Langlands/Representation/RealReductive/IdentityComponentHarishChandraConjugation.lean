import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentRoots
import Langlands.Representation.RealReductive.IdentityComponentCompactConjugation

/-! # Harish-Chandra modules under component conjugation -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Filter Topology
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

set_option allowUnsafeReducibility true in
attribute [local reducible] HilbertRepresentation.conjNormal HilbertRepresentation.toFrechet

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- The complexified ambient adjoint action on the identity component. -/
def identityComponentComplexAdjoint (a : G) : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ (S).complexLieAlgebra :=
  R.identityComponentComplexLieEquiv.trans
    ((R.complexAdjoint a).trans R.identityComponentComplexLieEquiv.symm)

theorem identityComponentComplexAdjoint_tmul (a : G) (z : ℂ) (X : (S).lieAlgebra) :
    R.identityComponentComplexAdjoint a (z ⊗ₜ[ℝ] X) =
      z ⊗ₜ[ℝ] R.identityComponentAdjoint a X := by
  apply R.identityComponentComplexLieEquiv.injective
  change R.identityComponentComplexLieEquiv
      (R.identityComponentComplexLieEquiv.symm
        (R.complexAdjoint a (R.identityComponentComplexLieEquiv (z ⊗ₜ[ℝ] X)))) = _
  rw [LieEquiv.apply_symm_apply, identityComponentComplexLieEquiv_tmul, complexAdjoint_tmul]
  change _ = R.identityComponentComplexLieEquiv (z ⊗ₜ[ℝ] R.identityComponentAdjoint a X)
  rw [identityComponentComplexLieEquiv_tmul]
  congr 1

private theorem conjNormal_exp_smul (a : G) (X : (S).lieAlgebra) (t : ℝ) :
    MulAut.conjNormal a ((S).exp (t • X)) =
      (S).exp (t • R.identityComponentAdjoint a X) := by
  rw [← R.exp_identityComponentAdjoint, map_smul]

private theorem hasLieDerivativeFrechet_conjNormal_iff
    (π : HilbertRepresentation.{v, w} H) (a : G) (X : (S).lieAlgebra)
    (x y : π.Space) :
    HasLieDerivativeFrechet (S) (π.conjNormal a).toFrechet X x y ↔
      HasLieDerivativeFrechet (S) π.toFrechet (R.identityComponentAdjoint a X) x y := by
  change Tendsto (fun t : ℝ => t⁻¹ • (π.toFrechet.action
      (MulAut.conjNormal a ((S).exp (t • X))) x - x)) (𝓝[≠] 0) (𝓝 y) ↔ _
  simp only [R.conjNormal_exp_smul, HasLieDerivativeFrechet]

private theorem lieDerivativeFrechet_conjNormal
    (π : HilbertRepresentation.{v, w} H) (a : G) (X : (S).lieAlgebra) (x : π.Space) :
    lieDerivativeFrechet (S) (π.conjNormal a).toFrechet X x =
      lieDerivativeFrechet (S) π.toFrechet (R.identityComponentAdjoint a X) x := by
  change limUnder (𝓝[≠] (0 : ℝ)) (fun t : ℝ => t⁻¹ • (π.toFrechet.action
    (MulAut.conjNormal a ((S).exp (t • X))) x - x)) = _
  simp only [R.conjNormal_exp_smul, lieDerivativeFrechet]

private theorem iteratedLieDerivativeFrechet_conjNormal
    (π : HilbertRepresentation.{v, w} H) (a : G) (Xs : List (S).lieAlgebra) (x : π.Space) :
    iteratedLieDerivativeFrechet (S) (π.conjNormal a).toFrechet Xs x =
      iteratedLieDerivativeFrechet (S) π.toFrechet (Xs.map (R.identityComponentAdjoint a)) x := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    simp only [List.map_cons, iteratedLieDerivativeFrechet_cons,
      R.lieDerivativeFrechet_conjNormal π, ih]

private theorem mem_smoothVectors_conjNormal_iff
    (π : HilbertRepresentation.{v, w} H) (a : G) (x : π.Space) :
    x ∈ smoothVectorsFrechet (S) (π.conjNormal a).toFrechet ↔
      x ∈ smoothVectorsFrechet (S) π.toFrechet := by
  rw [mem_smoothVectorsFrechet_iff, mem_smoothVectorsFrechet_iff]
  constructor
  · intro hx Ys
    obtain ⟨Xs, rfl⟩ := (R.identityComponentAdjoint a).surjective.list_map Ys
    refine ⟨fun Y => ?_, π.continuous_action.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨X, rfl⟩ := (R.identityComponentAdjoint a).surjective Y
    simpa only [R.iteratedLieDerivativeFrechet_conjNormal π,
      R.hasLieDerivativeFrechet_conjNormal_iff π, List.map_cons, LieEquiv.coe_toLieHom] using
        (hx Xs).1 X
  · intro hx Xs
    refine ⟨fun X => ?_, (π.conjNormal a).continuous_action.comp
      (continuous_id.prodMk continuous_const)⟩
    simpa only [R.iteratedLieDerivativeFrechet_conjNormal π,
      R.hasLieDerivativeFrechet_conjNormal_iff π, List.map_cons] using
        (hx (Xs.map (R.identityComponentAdjoint a))).1 (R.identityComponentAdjoint a X)

private theorem mem_harishChandraSpace_conjNormal_iff
    (π : HilbertRepresentation.{v, w} H) (k : R.maximalCompact) (x : π.Space) :
    x ∈ harishChandraSpace (S) (π.conjNormal (k : G)).toFrechet ↔
      x ∈ harishChandraSpace (S) π.toFrechet := by
  rw [mem_harishChandraSpace_iff, mem_harishChandraSpace_iff,
    R.mem_smoothVectors_conjNormal_iff π]
  refine and_congr_left fun _ => ?_
  rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
  have hrange :
      (Set.range fun j : (S).maximalCompact =>
        (π.conjNormal (k : G)).toFrechet.linearRepresentation (j : H) x) =
      (Set.range fun j : (S).maximalCompact => π.toFrechet.linearRepresentation (j : H) x) :=
    (R.identityComponentCompactConj k).surjective.range_comp
      (fun j : (S).maximalCompact => π.toFrechet.linearRepresentation (j : H) x)
  rw [hrange]

/-- The Harish-Chandra spaces before and after compact conjugation consist
of the same carrier vectors. -/
def harishChandraSpaceConjNormalEquiv
    (π : HilbertRepresentation.{v, w} H) (k : R.maximalCompact) :
    harishChandraSpace (S) (π.conjNormal (k : G)).toFrechet ≃ₗ[ℂ]
      harishChandraSpace (S) π.toFrechet where
  toFun x := ⟨x.1, (R.mem_harishChandraSpace_conjNormal_iff π k x.1).mp x.2⟩
  invFun x := ⟨x.1, (R.mem_harishChandraSpace_conjNormal_iff π k x.1).mpr x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem complexification_linearMap_ext {L M : Type*} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup M] [Module ℂ M] {f g : ℂ ⊗[ℝ] L →ₗ[ℂ] M}
    (h : ∀ X : L, f ((1 : ℂ) ⊗ₜ[ℝ] X) = g ((1 : ℂ) ⊗ₜ[ℝ] X)) : f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z X
  have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz, map_smul, map_smul, h]

private theorem conjNormal_compact_action (π : HilbertRepresentation.{v, w} H)
    (k : R.maximalCompact) (j : (S).maximalCompact) (x : π.Space) :
    (π.conjNormal (k : G)).toFrechet.action (j : H) x =
      π.toFrechet.action (R.identityComponentCompactConj k j : H) x := rfl

set_option maxHeartbeats 600000 in
private theorem harishChandraModuleOf_conjNormal_compact
    (π : HilbertRepresentation.{v, w} H) (k : R.maximalCompact) {ρ d ρ' d'}
    (h : IsHarishChandraModuleOf (S) π.toFrechet ρ d)
    (h' : IsHarishChandraModuleOf (S) (π.conjNormal (k : G)).toFrechet ρ' d')
    (j : (S).maximalCompact) (x : harishChandraSpace (S) (π.conjNormal (k : G)).toFrechet) :
    let e := R.harishChandraSpaceConjNormalEquiv π k
    e (ρ' j x) = ρ (R.identityComponentCompactConj k j) (e x) := by
  let e := R.harishChandraSpaceConjNormalEquiv π k
  apply Subtype.ext
  exact (h'.1 j x).trans ((R.conjNormal_compact_action π k j x.1).trans
    (h.1 (R.identityComponentCompactConj k j) (e x)).symm)

set_option maxHeartbeats 600000 in
private theorem harishChandraModuleOf_conjNormal_lie
    (π : HilbertRepresentation.{v, w} H) (k : R.maximalCompact) {ρ d ρ' d'}
    (h : IsHarishChandraModuleOf (S) π.toFrechet ρ d)
    (h' : IsHarishChandraModuleOf (S) (π.conjNormal (k : G)).toFrechet ρ' d')
    (Y : (S).complexLieAlgebra) (x : harishChandraSpace (S) (π.conjNormal (k : G)).toFrechet) :
    let e := R.harishChandraSpaceConjNormalEquiv π k
    e (d' Y x) = d (R.identityComponentComplexAdjoint (k : G) Y) (e x) := by
  let e := R.harishChandraSpaceConjNormalEquiv π k
  let f := e.toLinearMap.comp ((LinearMap.applyₗ (R := ℂ) x).comp d'.toLinearMap)
  let g := (LinearMap.applyₗ (R := ℂ) (e x)).comp
    (d.toLinearMap.comp (R.identityComponentComplexAdjoint (k : G)).toLinearEquiv.toLinearMap)
  have hfg : f = g := by
    apply complexification_linearMap_ext
    intro X
    change e (d' ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
      d (R.identityComponentComplexAdjoint (k : G) ((1 : ℂ) ⊗ₜ[ℝ] X)) (e x)
    rw [R.identityComponentComplexAdjoint_tmul]
    apply Subtype.ext
    exact (h'.2.1 X x).trans
      ((R.lieDerivativeFrechet_conjNormal π (k : G) X x.1).trans
        (h.2.1 (R.identityComponentAdjoint (k : G) X) (e x)).symm)
  exact DFunLike.congr_fun hfg Y

/-- Compact conjugation of the Hilbert action pulls back the compact and Lie
actions on Harish-Chandra vectors along their respective automorphisms. -/
theorem exists_harishChandraModuleOf_conjNormal (π : HilbertRepresentation.{v, w} H)
    (k : R.maximalCompact)
    {ρ : Representation ℂ (S).maximalCompact (harishChandraSpace (S) π.toFrechet)}
    {d : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace (S) π.toFrechet)}
    (h : IsHarishChandraModuleOf (S) π.toFrechet ρ d) :
    let π' := (π.conjNormal (k : G)).toFrechet
    let e := R.harishChandraSpaceConjNormalEquiv π k
    ∃ (ρ' : Representation ℂ (S).maximalCompact (harishChandraSpace (S) π'))
      (d' : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace (S) π')),
      IsHarishChandraModuleOf (S) π' ρ' d' ∧
      (∀ j (x : harishChandraSpace (S) π'),
        e (ρ' j x) = ρ (R.identityComponentCompactConj k j) (e x)) ∧
      (∀ Y (x : harishChandraSpace (S) π'),
        e (d' Y x) = d (R.identityComponentComplexAdjoint (k : G) Y) (e x)) := by
  let π' := (π.conjNormal (k : G)).toFrechet
  let ρ' := harishChandraKAction (S) π'
  let d' := harishChandraLieAction (S) π'
  have h' : IsHarishChandraModuleOf (S) π' ρ' d' :=
    isHarishChandraModuleOf_harishChandra (S) π'
  exact ⟨ρ', d', h', R.harishChandraModuleOf_conjNormal_compact π k h h',
    R.harishChandraModuleOf_conjNormal_lie π k h h'⟩

end Langlands.RealReductive.RealReductiveGroup
