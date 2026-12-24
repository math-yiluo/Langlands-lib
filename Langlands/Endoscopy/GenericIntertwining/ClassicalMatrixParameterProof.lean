import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameter
import Langlands.Endoscopy.GenericIntertwining.MatrixWeightPairsProof
import Langlands.Endoscopy.GenericIntertwining.PinnedRootMatricesProof
import Langlands.Endoscopy.GenericIntertwining.LeviRootMatricesProof

/-! # From ambient matrices to the local weight parameters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalPinned LiftScalar MatrixWeight OppositeRoot
open WeilDeligneRepresentation.LinearAlgebra
open scoped Classical

universe u v

namespace ClassicalMatrix

variable {k : Kind} {m n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] {ν : G →* ℂˣ}
  {A : WeilDeligneRepresentation.{0,u,v} ℂ G ν}
  {L : Levi k n} {R : A →ₗ[ℂ] Mat m} {ξ : Fin m → Lattice n} {η : G →ₜ* ℂˣ}
  {P : Path (Weight n)} {w : G} {τ : Lattice n →+ Additive ℂˣ}

/-- The diagram action factors through a character of order at most two. -/
theorem Diagram.continuous (D : Diagram L R ξ η) (hs : η ^ 2 = 1) (β : Weight n) :
    (D.pin β).IsContinuous := by
  have hsq (g : G) : (η g : ℂ) ^ 2 = 1 := by
    have he := congrArg (fun f : G →ₜ* ℂˣ => (f g : ℂ)) hs
    simpa [pow_two] using he
  have hc : IsLocallyConstant D.ρ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hn : (η g : ℂ) ≠ -(η g : ℂ) := by
      intro he
      exact (η g).ne_zero (by linear_combination he / 2)
    have ho : IsOpen {x | (η x : ℂ) ≠ -(η g : ℂ)} :=
      isOpen_ne_fun (Units.continuous_val.comp η.continuous) continuous_const
    filter_upwards [ho.mem_nhds hn] with h hh
    have he : η h = η g := Units.ext ((sq_eq_sq_iff_eq_or_eq_neg.mp
      ((hsq h).trans (hsq g).symm)).resolve_right hh)
    have hk := D.kernel (h * g⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
    calc
      D.ρ h = D.ρ (h * g⁻¹ * g) := by rw [inv_mul_cancel_right]
      _ = D.ρ g := by rw [map_mul, hk, one_mul]
  have hρ : (FiniteRepresentation.of D.ρ).IsContinuous := by
    let : TopologicalSpace (Module.End ℂ A) := moduleTopology ℂ (Module.End ℂ A)
    exact hc.continuous
  exact FiniteRepresentation.isContinuous_subrepresentation hρ (D.sub β)

/-- The same ambient triangular matrix works on all returning weights. -/
theorem Model.levi (M : Model L P w η R ξ τ) (β : Weight n) (hb : β ∈ P.returning)
    (h : IsStable A (fibre L R ξ β)) :
    LeviPart ((subpair (fibre L R ξ β) h).representation w)
      ((M.diagram.pin β).representation w) τ (lines L β) := by
  obtain ⟨B,hB⟩ := M.basis β hb
  let Y := fibre L R ξ β
  let C : Y →ₗ[ℂ] Mat m := M.read.comp Y.subtype
  let Z : Y ≃ₗ[ℂ] Y := LinearMap.GeneralLinearGroup.toLinearEquiv
    ((M.diagram.pin β).representation.asGroupHom w)
  exact leviRootMatrices _ Z (LinearEquiv.refl ℂ Y) τ (lines L β) B ξ C
    (M.injective.comp Y.subtype_injective) hB M.U M.triangular M.diagonal
    (fun x => M.conjugation x.val)

end ClassicalMatrix

open ClassicalMatrix

theorem classicalMatrixParameter : ClassicalMatrixParameterStatement.{u,v} := by
  constructor
  · intro p _ F E ψ k m n L hL P w S hS A ha R ξ τ M
    have hs : S.sign ^ 2 = 1 := by
      cases S with
      | split =>
        ext g
        simp [PadicClassical.Splitting.sign, pow_two]
      | quadratic _ _ _ _ h _ => exact h
    obtain ⟨h,hc,hd⟩ := matrixWeightPairs A ha R _ M.adjoint
    refine ⟨h, ⟨S, hS, _, hc, fun β _ => hd β, τ, M.diagram.pin,
      M.diagram.continuous hs, ?_, fun β hb => M.levi β hb (h β)⟩, rfl, rfl, rfl, rfl⟩
    exact fun β hb => pinnedRootMatrices _ hs L hL β _ (M.pinned β hb)
  · intro G _ _ k m n L hL P w η hs V A R ξ τ M
    obtain ⟨h,hc,hd⟩ := matrixWeightPairs A V.property R _ M.adjoint
    refine ⟨h, ⟨fun β => ⟨_, hc β⟩, ?_, τ, fun β => ⟨_, M.diagram.continuous hs β⟩,
      ?_, fun β hb => M.levi β hb (h β)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
    · intro β _
      obtain ⟨e⟩ := hd β
      exact ⟨e.representationEquiv⟩
    · exact fun β hb => pinnedRootMatrices _ hs L hL β _ (M.pinned β hb)

end Langlands.Endoscopy.GenericIntertwining
