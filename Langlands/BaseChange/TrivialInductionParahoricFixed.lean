import Langlands.BaseChange.ParabolicParahoricDoubleCosets
import Langlands.BaseChange.SubfieldOrbitalDescent
import Langlands.Representation.Induction.TransversalFixedVectorProof

/-! # Parahoric fixed vectors of induction from a trivial parabolic -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric Langlands.Induction
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

private theorem fixedVectors_trivial_equiv {P : Type u} [Group P] (L : Subgroup P) :
    Nonempty (fixedVectors (Representation.trivial ℂ P ℂ) L ≃ₗ[ℂ] ℂ) :=
  ⟨{
    toFun := Subtype.val
    invFun := fun v => ⟨v, fun _ => rfl⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }⟩

/-- In the unnormalized induction of the trivial representation of a
standard parabolic, the fixed vectors of a standard parahoric are the
scalar functions on the corresponding finite Weyl representatives. -/
def TrivialInductionParahoricFixedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (π : 𝒪[F]), Irreducible π →
    ∀ (m : ℕ) (B C : BlockShape (m + 1)),
      Nonempty ((fixedVectors
        (smoothInduced (B.parabolic F) (Representation.trivial ℂ (B.parabolic F) ℂ))
        (J0 F (blkOf C))) ≃ₗ[ℂ] (MinimalRepresentatives B C → ℂ))

/-- Restriction to integral lifts of the minimal Weyl representatives
identifies each fixed function with its values at the double cosets. -/
theorem trivialInductionParahoricFixed : TrivialInductionParahoricFixedStatement.{u} := by
  intro F _ _ _ _ π hπ m B C
  let P := B.parabolic F
  let K : OpenSubgroup (GeneralLinear (m + 1) F) :=
    ⟨J0 F (blkOf C), SubfieldOrbitalDescent.isOpen_J0 hπ C⟩
  let W := MinimalRepresentatives B C
  let rep (w : W) : GeneralLinear (m + 1) F :=
    (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹).val
  let Ω := Set.range rep
  let σ := Representation.trivial ℂ P ℂ
  have hbij : Function.Bijective (fun w : W => DoubleCoset.mk P K.toSubgroup (rep w)) :=
    parabolicParahoricRepresentative_bijective F m B C
  have hrep : Function.Injective rep := by
    intro w w' h
    exact hbij.1 (congrArg (DoubleCoset.mk P K.toSubgroup) h)
  let eΩ : W ≃ Ω := Equiv.ofInjective rep hrep
  have hcover (x : GeneralLinear (m + 1) F) :
      ∃ ω ∈ Ω, ∃ p ∈ P, ∃ k ∈ K.toSubgroup, x = p * ω * k := by
    obtain ⟨w, hw⟩ := hbij.2 (DoubleCoset.mk P K.toSubgroup x)
    exact ⟨rep w, Set.mem_range_self w, DoubleCoset.eq.mp hw⟩
  have hdistinct : Function.Injective (fun ω : Ω => DoubleCoset.mk P K.toSubgroup ω.val) := by
    intro ω ω' h
    obtain ⟨w, rfl⟩ := eΩ.surjective ω
    obtain ⟨w', rfl⟩ := eΩ.surjective ω'
    exact congrArg eΩ (hbij.1 h)
  obtain ⟨⟨E, _⟩, _⟩ := inducedFixedVectorTransversal ℂ (GeneralLinear (m + 1) F)
    ℂ P σ K (SubfieldOrbitalDescent.isCompact_J0 hπ C) Ω hcover hdistinct
  let eFiber (ω : Ω) : fixedVectors σ (conjOpenSubgroup P K ω).toSubgroup ≃ₗ[ℂ] ℂ :=
    (fixedVectors_trivial_equiv _).some
  exact ⟨E.trans ((LinearEquiv.piCongrRight eFiber).trans
    (LinearEquiv.piCongrLeft ℂ (fun _ : W => ℂ) eΩ.symm))⟩

/-- Consequently the fixed-space dimension is the number of minimal
representatives for the two block Weyl subgroups. -/
theorem finrank_trivialInduction_parahoricFixed (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (π : 𝒪[F]) (hπ : Irreducible π)
    (m : ℕ) (B C : BlockShape (m + 1)) :
    Module.finrank ℂ (fixedVectors
      (smoothInduced (B.parabolic F) (Representation.trivial ℂ (B.parabolic F) ℂ))
      (J0 F (blkOf C))) = Nat.card (MinimalRepresentatives B C) := by
  obtain ⟨E⟩ := trivialInductionParahoricFixed F π hπ m B C
  let := Fintype.ofFinite (MinimalRepresentatives B C)
  rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Langlands.BaseChange
