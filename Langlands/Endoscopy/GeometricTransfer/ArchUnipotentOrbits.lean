import Langlands.Endoscopy.GeometricTransfer.ArchOrbitOrthogonal
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitFiniteness

/-! # Finite unipotent conjugacy support over the real and complex fields -/

noncomputable section
open Set Matrix CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Group.AlgebraicMatrixPowers Langlands.HarmonicAnalysis.UnitConjugation
open scoped SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A finite family of rational unipotent elements meeting every rational
unipotent conjugacy class. -/
structure UnipotentRepresentatives (G : GroupScheme (Spec (CommRingCat.of F))) where
  reps : Set (rationalPoints G)
  finite : reps.Finite
  inside : ∀ x ∈ reps, unipotentPoint x
  covers : ∀ x : rationalPoints G, unipotentPoint x →
    ∃ y ∈ reps, ∃ g : rationalPoints G, g⁻¹ * y * g = x

namespace UnipotentRepresentatives

theorem matrices {n : Type} [Fintype n] [DecidableEq n]
    (H : Subgroup (GL n F)) (hstar : ∀ a ∈ H, star a ∈ H)
    (hpoly : IsPolynomiallyDefined H) :
    ∃ S : Set (GL n F), S.Finite ∧ S ⊆ H ∧
      ∀ x ∈ H, IsNilpotent (x.val - 1) → ∃ y ∈ S, ∃ a ∈ H, a * y * a⁻¹ = x := by
  classical
  obtain ⟨s, hs, hrep⟩ := nilpotentOrbitFiniteness (Matrix n n F)
  let t : s → GL n F := fun i => (hs i i.property).isUnit_one_add.unit
  choose B hB hf hcover using fun i : s => LieProjection.finite_conjugacy H hstar hpoly (t i)
  refine ⟨⋃ i, B i, finite_iUnion hf, iUnion_subset hB, ?_⟩
  intro x hx hn
  obtain ⟨N, hN, g, hg⟩ := hrep _ hn
  let i : s := ⟨N, hN⟩
  have he : g * t i * g⁻¹ = x := by
    apply Units.ext
    change g.val * (1 + N) * (g⁻¹).val = x.val
    rw [mul_add, mul_one, add_mul, Units.mul_inv, hg, add_sub_cancel]
  obtain ⟨y, hy, a, ha, hay⟩ := hcover i x hx ⟨g, he⟩
  exact ⟨y, mem_iUnion.mpr ⟨i, hy⟩, a, ha, hay⟩

theorem range {d : ℕ} (ρ : MatrixRepresentation G (Fin d)) :
    ρ.rationalMatrix.range = (ρ.affineMatrix (CommAlgCat.of F F)).range := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (JordanComponents.rationalMatrix_eq_affineMatrix ρ g).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(rationalPointEquiv F G.X).symm g, ?_⟩
    rw [JordanComponents.rationalMatrix_eq_affineMatrix]
    exact congrArg (ρ.affineMatrix (CommAlgCat.of F F))
      ((rationalPointEquiv F G.X).apply_symm_apply g)

theorem exists_reps (hG : IsConnectedReductive G) : Nonempty (UnipotentRepresentatives G) := by
  obtain ⟨d, ρ, hρ, hs⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement F G hG
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have hp := ρ.affineMatrix_range_isPolynomiallyDefined F
  rw [← range ρ] at hs hp
  obtain ⟨S, hf, hS, hc⟩ := matrices ρ.rationalMatrix.range hs hp
  refine ⟨ρ.rationalMatrix ⁻¹' S ∩ {y | unipotentPoint y},
    (hf.preimage ρ.rationalMatrix_injective.injOn).inter_of_left _,
    fun _ hy => hy.2, ?_⟩
  intro x hx
  obtain ⟨y, hy, a, ha, he⟩ := hc _ ⟨x, rfl⟩ (hx d ρ)
  obtain ⟨v, rfl⟩ := hS hy
  obtain ⟨g, rfl⟩ := ha
  have hv : g * v * g⁻¹ = x := ρ.rationalMatrix_injective (by rw [map_mul, map_mul, map_inv, he])
  refine ⟨v, ⟨hy, ?_⟩, g⁻¹, by rwa [inv_inv]⟩
  have h := hx.conj g⁻¹
  rw [← hv, show g⁻¹ * (g * v * g⁻¹) * (g⁻¹)⁻¹ = v by group] at h
  exact h

end UnipotentRepresentatives
end Langlands.Endoscopy.GeometricTransfer
