import Langlands.Endoscopy.Weighted.DiagramLeviTransfer
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof
import Langlands.Endoscopy.Weighted.StandardCorootFaceProof

/-! # The nonstandard Levi pair selected by common real directions: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

namespace DiagramLeviTransferProof

variable {D E F A B : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D E F A B}

/-- The two real coroot tests agree: the integral comparison multiplies the
matched coroot by the positive multiplier of the root table. -/
theorem real_test (P : DiagramRootTable T) (r : DualDirections E) (i : A.I) :
    r (T.e₁ (A.datum.coroot i)) = 0 ↔
      r (T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i))))) = 0 := by
  obtain ⟨hpos, -, hcor, -⟩ := diagramRootScale T P i
  rw [hcor, map_nsmul, smul_eq_zero, or_iff_right hpos.ne']

/-- The matching of the root table carries the first Levi onto the second. -/
theorem image_firstLevi (P : DiagramRootTable T) (R : Submodule ℝ (DualDirections E)) :
    P.matchRoot '' T.firstLevi R = T.secondLevi R := by
  ext j
  obtain ⟨i, rfl⟩ := P.matchRoot.surjective j
  rw [P.matchRoot.injective.mem_set_image]
  simp only [DiagramTorusMaps.firstLevi, DiagramTorusMaps.secondLevi, Set.mem_ofPred_eq]
  exact forall₂_congr fun r _ => real_test P r i

/-- A rational cocharacter has a nonzero integral multiple in the lattice. -/
theorem exists_int_smul_eq (C : BasedDatum.{0,0,0}) (z : C.YQ) :
    ∃ (s : ℤ) (y : C.Y), s ≠ 0 ∧ s • z = ratMap C.Y y := by
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ C.Y 1) z
  refine ⟨s, y, nonZeroDivisors.coe_ne_zero s, ?_⟩
  rw [← Submonoid.smul_def]
  exact hs

/-- A cocharacter defining the first Levi, transported by the isogeny and
multiplied by a nonzero integer, defines the matched second Levi. -/
theorem levi_second {P : DiagramRootTable T} {ψ : Isogeny A B} (hψ : IsDiagramIsogeny P ψ)
    {S : Set A.I} (hS : ∃ y : A.Y, S = {i | A.datum.toLinearMap (A.datum.root i) y = 0}) :
    ∃ y : B.Y, P.matchRoot '' S = {j | B.datum.toLinearMap (B.datum.root j) y = 0} := by
  obtain ⟨y₀, rfl⟩ := hS
  obtain ⟨s, y, hs, hy⟩ := exists_int_smul_eq B (ψ.push (ratMap A.Y y₀))
  refine ⟨y, ?_⟩
  ext j
  obtain ⟨i, rfl⟩ := P.matchRoot.surjective j
  rw [P.matchRoot.injective.mem_set_image]
  simp only [Set.mem_ofPred_eq]
  have key : (B.datum.toLinearMap (B.datum.root (P.matchRoot i)) y : ℚ) =
      (s : ℚ) * ((P.multiplier i : ℚ)⁻¹ * (A.datum.toLinearMap (A.datum.root i) y₀ : ℚ)) := by
    calc (B.datum.toLinearMap (B.datum.root (P.matchRoot i)) y : ℚ)
        = B.pairing (ratMap B.X (B.datum.root (P.matchRoot i))) (ratMap B.Y y) :=
          (DiagramIsogeny.pairing_ratMap B _ _).symm
      _ = B.pairing (ratMap B.X (B.datum.root (P.matchRoot i)))
            (s • ψ.push (ratMap A.Y y₀)) := by rw [hy]
      _ = s • A.pairing (ψ.pull (ratMap B.X (B.datum.root (P.matchRoot i))))
            (ratMap A.Y y₀) := by rw [map_zsmul, ψ.transpose]
      _ = (s : ℚ) * ((P.multiplier i : ℚ)⁻¹ *
            (A.datum.toLinearMap (A.datum.root i) y₀ : ℚ)) := by
          rw [hψ.pull i, map_smul, LinearMap.smul_apply, DiagramIsogeny.pairing_ratMap,
            smul_eq_mul, zsmul_eq_mul]
  have hk : (P.multiplier i : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (DiagramIsogeny.multiplier_ne_zero P diagramRootScale i)
  have hs' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.2 hs
  constructor
  · intro h
    have h' : (B.datum.toLinearMap (B.datum.root (P.matchRoot i)) y : ℚ) = 0 := by
      rw [key, h, Int.cast_zero, mul_zero, mul_zero]
    exact_mod_cast h'
  · intro h
    have h' : (s : ℚ) * ((P.multiplier i : ℚ)⁻¹ *
        (A.datum.toLinearMap (A.datum.root i) y₀ : ℚ)) = 0 := by
      rw [← key, h, Int.cast_zero]
    have h'' : (A.datum.toLinearMap (A.datum.root i) y₀ : ℚ) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hs')).resolve_left hk
    exact_mod_cast h''

/-- The second action preserves the image of a first Levi stable under the first action. -/
theorem stable_second {Γ : Type} [Group Γ] {P : DiagramRootTable T}
    {a : Γ →* A.datum.Aut} {b : Γ →* B.datum.Aut} (hab : DiagramBasedActions P a b)
    {S : Set A.I} (hS : ∀ γ, (a γ).indexEquiv '' S = S) (γ : Γ) :
    (b γ).indexEquiv '' (P.matchRoot '' S) = P.matchRoot '' S := by
  calc (b γ).indexEquiv '' (P.matchRoot '' S) = P.matchRoot '' ((a γ).indexEquiv '' S) := by
        rw [Set.image_image, Set.image_image]
        exact Set.image_congr fun i _ => (hab.intertwine γ i).symm
    _ = P.matchRoot '' S := by rw [hS γ]

end DiagramLeviTransferProof

open DiagramLeviTransferProof in
/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3 and 6.3:
the two real coroot tests agree, and a first Levi given by a chamber face is
transported by the diagram isogeny to a standard pair of Levis with the
prescribed common action. -/
theorem diagramLeviTransfer (D E F A B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ] :
    DiagramLeviTransferStatement D E F A B Γ := by
  intro T
  refine ⟨fun P r i => real_test P r i, fun R C => ⟨image_firstLevi C.table R, ?_⟩⟩
  obtain ⟨ψ, hψ, hact⟩ := diagramIsogeny.{0} T C.table C.semisimple₁ C.semisimple₂
  obtain ⟨ρ, h₁, h₂⟩ := hact Γ C.first C.second C.actions
  have himage := image_firstLevi C.table R
  have hsymm : C.table.matchRoot.symm '' T.secondLevi R = T.firstLevi R := by
    rw [← himage, Equiv.symm_image_image]
  have hk (i : A.I) : (C.table.multiplier i : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (DiagramIsogeny.multiplier_ne_zero C.table diagramRootScale i)
  let M : LeviPair ρ :=
    { first := T.firstLevi R
      second := T.secondLevi R
      levi₁ := by rw [h₁]; exact C.levi
      levi₂ := by
        refine ⟨?_, fun γ => ?_⟩
        · rw [← himage]
          exact levi_second hψ C.levi.1
        · rw [h₂, ← himage]
          exact stable_second C.actions C.levi.2 γ
      roots := DiagramIsogeny.carriesLines_of ψ.pull (ratMap B.X ∘ B.datum.root)
        (ratMap A.X ∘ A.datum.root) C.table.matchRoot.symm
        (fun j => (C.table.multiplier (C.table.matchRoot.symm j) : ℚ)⁻¹)
        (fun j => hk _)
        (fun j => by
          have h := hψ.pull (C.table.matchRoot.symm j)
          rw [Equiv.apply_symm_apply] at h
          exact h)
        hsymm
      coroots := DiagramIsogeny.carriesLines_of ψ.push (ratMap A.Y ∘ A.datum.coroot)
        (ratMap B.Y ∘ B.datum.coroot) C.table.matchRoot
        (fun i => (C.table.multiplier i : ℚ)⁻¹) hk hψ.push himage }
  refine ⟨⟨ψ, hψ, ρ, h₁, h₂, M, rfl, rfl, ?_⟩⟩
  have hface := standardCorootFace M
  refine (hface.2 C.table.matchRoot C.table.based ?_).1 (hface.1.2 C.chamber)
  intro i _
  exact ⟨(C.table.multiplier i : ℚ)⁻¹,
    inv_pos.2 (Nat.cast_pos.2 (diagramRootScale T C.table i).1), hψ.push i⟩

end Langlands.Endoscopy.Weighted
