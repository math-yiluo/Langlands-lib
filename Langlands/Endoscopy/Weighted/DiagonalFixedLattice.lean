import Langlands.Endoscopy.Weighted.DiagonalToralLift
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof
import Langlands.Endoscopy.Weighted.CenterFlatIndex

/-! # The integral fixed lattice of the generic toral lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InvariantFrame
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 13000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integral forms in the fixed part of the Levi flat. -/
def integralFixedFlat (ρ : Γ →* D.datum.Aut) (S : Set D.I) : Submodule ℤ (D.X →ₗ[ℤ] ℤ) where
  carrier := {z | (∀ i ∈ S, z (D.datum.root i) = 0) ∧ ∀ g χ, z ((ρ g).weightEquiv χ) = z χ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i hi => (congrArg₂ (· + ·) (hx.1 i hi) (hy.1 i hi)).trans (zero_add _),
      fun g χ => congrArg₂ (· + ·) (hx.2 g χ) (hy.2 g χ)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun i hi => (congrArg (c • ·) (hx.1 i hi)).trans (smul_zero _),
      fun g χ => congrArg (c • ·) (hx.2 g χ)⟩

theorem mem_integralFixedFlat_iff (e : V ≃ₗ[ℝ] RealCocharacters D) (y : D.Y) :
    D.datum.flip.toPerfPair y ∈ integralFixedFlat ρ S ↔ vector e y ∈ fixedFlat e ρ S := by
  constructor
  · rintro ⟨hr, hg⟩
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      rw [Function.comp_apply, eval_vector, Int.cast_eq_zero]
      exact hr i hi
    · intro g x
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
        change a • e (vector e y) (ratMap D.X ((ρ g).weightEquiv x)) =
          a • e (vector e y) (ratMap D.X x)
        rw [eval_vector, eval_vector]
        exact congrArg (fun t : ℤ => a • (t : ℝ)) (hg g x)
      | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  · rintro ⟨hr, hg⟩
    constructor
    · intro i hi
      have h : e (vector e y) (ratMap D.X (D.datum.root i)) = 0 := hr _ ⟨i, hi, rfl⟩
      rwa [eval_vector, Int.cast_eq_zero] at h
    · intro g χ
      have h : e (vector e y) (ratMap D.X ((ρ g).weightEquiv χ)) =
          e (vector e y) (ratMap D.X χ) := hg g (ratMap D.X χ)
      rwa [eval_vector, eval_vector, Int.cast_inj] at h

theorem RootInduction.integralFixedFlat_eq [FiniteDimensional ℝ V]
    (R : RootInduction ρ σ S M) {e : V ≃ₗ[ℝ] RealCocharacters D} (he : InvariantFrame σ e) :
    integralFixedFlat σ M = integralFixedFlat ρ S := by
  have h := (he.center_index_iff (he.twist R) R.center_le).mp R.elliptic
  ext z
  obtain ⟨y, rfl⟩ := D.datum.flip.toPerfPair.surjective z
  rw [mem_integralFixedFlat_iff e, mem_integralFixedFlat_iff e, h]

namespace ToralGaloisAction
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {X : ToralPoint D L}

/-- Fixed cocharacters of the corrected lattice action. -/
def fixedCocharacters {r : Gal(L/F) →* D.datum.Aut} (A : ToralGaloisAction r S X) :
    Submodule ℤ (D.X →ₗ[ℤ] ℤ) where
  carrier := {z | ∀ τ χ, z (A.action τ χ) = z χ}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy τ χ => congrArg₂ (· + ·) (hx τ χ) (hy τ χ)
  smul_mem' := fun c _ hx τ χ => congrArg (c • ·) (hx τ χ)

theorem mem_fixedCocharacters {r : Gal(L/F) →* D.datum.Aut} (A : ToralGaloisAction r S X)
    {z : D.X →ₗ[ℤ] ℤ} : z ∈ A.fixedCocharacters ↔ ∀ τ χ, z (A.action τ χ) = z χ := Iff.rfl

theorem fixedCocharacters_eq {p : Gal(L/F) →* Γ} (A : ToralGaloisAction (ρ.comp p) S X)
    (hp : Function.Surjective p) (he : ∃ τ, IsLeviElliptic S (A.action τ)) :
    A.fixedCocharacters = integralFixedFlat ρ S := by
  ext z
  rw [mem_fixedCocharacters]
  have h (hz : ∀ i ∈ S, z (D.datum.root i) = 0) (τ : Gal(L/F)) (χ : D.X) :
      z (A.action τ χ) = z ((ρ (p τ)).weightEquiv χ) := by
    obtain ⟨w, hw, e⟩ := A.coset τ
    rw [e]
    exact leviWeyl_fixes hw z hz _
  constructor
  · intro hz
    obtain ⟨τ, hτ⟩ := he
    have hr := hτ z (hz τ)
    refine ⟨hr, fun g χ => ?_⟩
    obtain ⟨γ, rfl⟩ := hp g
    exact (h hr γ χ).symm.trans (hz γ χ)
  · rintro ⟨hr, hg⟩ τ χ
    exact (h hr τ χ).trans (hg (p τ) χ)

end ToralGaloisAction

namespace RootInduction.DiagonalModel.GenericLift
variable [Finite Γ] {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Normal F L]
    [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)

theorem fixed_endoscopic : G.descent.fixedCocharacters = integralFixedFlat ρ S := by
  obtain ⟨τ, _, hτ⟩ := G.elliptic
  exact G.descent.fixedCocharacters_eq (B.projection_surjective F E L) ⟨_, hτ⟩

theorem fixed_original [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
    (he : InvariantFrame σ e) : G.descent.fixedCocharacters = integralFixedFlat σ M :=
  G.fixed_endoscopic.trans (R.integralFixedFlat_eq he).symm

end RootInduction.DiagonalModel.GenericLift
end Langlands.Endoscopy.Weighted
