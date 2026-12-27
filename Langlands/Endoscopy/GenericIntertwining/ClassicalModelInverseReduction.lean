import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalModelInverseStatement
import Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityOnProof

/-! # The inverse law on the matrix models from the product law

`ClassicalModelInverseStatement` follows from `ClassicalModelProductStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open ClassicalTits LiftScalar Aubert.General
open scoped Classical Pointwise Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v a l g d

namespace ClassicalModelInverse

variable {n : ℕ}

/-- A composite fixing the initial roots has no direct inversions if the positive systems agree. -/
theorem direct_eq_empty {V : Type*} [AddCommGroup V] [DecidableEq V] (P : LiftScalar.Path V)
    (h₃ : P.P₃ = P.P₁) (hw : ∀ β ∈ P.P₁, P.w₂ (P.w₁ β) = β) : P.direct = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  simp only [LiftScalar.Path.direct, Finset.mem_filter] at hβ
  obtain ⟨-, h1, h2⟩ := hβ
  rw [hw β h1, h₃] at h2
  exact Finset.disjoint_left.mp P.disj₁ h1 (Finset.mem_neg.mpr ⟨-β, h2, neg_neg β⟩)

/-- The group identity represents the trivial signed permutation on any level. -/
theorem pinned_one {k : Kind} {K : Type l} [Field K] {G : Type g} [Group G]
    [TopologicalSpace G] (U : Frame k n K G) (L : Levi k n) (D : Parabolic G)
    (h1 : U.read 1 = 1) :
    U.Pinned L L D D (Signed.identity n) 1 := by
  have hin : ¬ outside k (Signed.identity n) := by simp [outside, Signed.flips, Signed.identity]
  have hc : connectedPart k (Signed.identity n) = Signed.identity n := by
    simp [connectedPart, hin]
  refine ⟨h1.trans (Pinning.matrix_id K).symm, ⟨fun _ => by simp, fun _ _ => by simp⟩,
    by simp [hin], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => ?_, fun _ _ => by simp⟩
    refine ⟨⟨fun _ _ => rfl, fun _ => by simp [Signed.act_identity], ?_⟩, rfl, fun _ _ _ => rfl⟩
    ext x
    simp [Signed.act_identity]
  · exact ⟨[], hc.symm, fun _ _ => Nat.zero_le _⟩
  · intro W hW
    have hw : W = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hW.2 [] hc.symm))
    simp [hw, h1, componentMatrix, hin]
  · intro y t
    simp [h1, Signed.act_identity]

end ClassicalModelInverse

open ClassicalModelInverse in
/-- `ModelInverse` on a frame with `U.read 1 = 1` follows from `ModelProduct` with
`N = L` and `D'' = D`. -/
theorem modelInverse_of_modelProduct {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ)
    {k : Kind} {n : ℕ} {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (U : Frame k n K G) (L M : Levi k n) (D D' : Parabolic G)
    (h : ModelProduct.{u,v,a,l,g,d} C U L M L D D' D) (h1 : U.read 1 = 1) :
    ModelInverse.{u,v,a,l,g,d} C U L M D D' := by
  intro hL a b hAa hAb hLa hMb hba P x c A R hW hF S hS m φ hφ ρ ξ τ Mo hs J hJ1 hJ2 hJ3 hJ4
    r s t hr hs' ht pr V _ _ π hπ hOcc Rπ Rπ' hmult hid hconj B f y
  change b.comp a = Signed.identity n at hba
  have hPin : U.Pinned L L D D (b.comp a) t.rep := by
    rw [hba, ht]
    exact pinned_one U L D h1
  have product := h hL a b hAa hAb hLa hMb P x c A R hW hF S hS φ hφ ρ ξ τ Mo hs J hJ1 hJ2 hJ3
    hJ4 r s t hr hs' hPin pr π hπ hOcc Rπ Rπ' hmult hconj
  have hid' : ∀ β : Lattice n, b.act (a.act β) = β := fun β => by
    rw [← Coroot.act_comp, hba, Signed.act_identity]
  have hPd : P.direct = ∅ := by
    refine direct_eq_empty P (by rw [hW.last, hW.first]) fun β _ => ?_
    funext y'
    have e₂ := hW.step₂.eval (P.w₁ β) (a.act y')
    rw [hid'] at e₂
    rw [e₂, hW.step₁.eval β y']
  have hRd : R.direct = ∅ := by
    refine direct_eq_empty R (by rw [hF.rel₃, hF.rel₁]) fun β _ => ?_
    rw [hF.step₁, hF.step₂, hid']
  have hdir : B.direct = 1 := by
    show (J.factors R C.e C.ε C.system C.μ C.Φ).multiplier P.direct R.direct = 1
    rw [hPd, hRd]
    simp [Factors.multiplier]
  have e := congrArg (fun T => D.eval (t.act π) (T f) y) product
  rw [hdir] at e
  rw [← normalizedIdentityOn t π Rπ ht hid f y]
  -- The induced map of `pr.cast π` keeps the values of a section.
  exact e.symm

/-- Take the third Levi and parabolic equal to the first in each of the four families. -/
theorem classicalModelInverse_of_product
    (h : ClassicalModelProductStatement.{u,v,a,l,g,d}) :
    ClassicalModelInverseStatement.{u,v,a,l,g,d} := by
  intro p _ F E ψ C
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h F E ψ C
  refine ⟨fun F₀ _ b n c c' => ?_, fun F₀ E₀ _ _ _ _ b n c c' => ?_,
    fun F₀ _ m δ K _ _ _ ϖ hϖ f f' => ?_,
    fun F₀ _ m δ K _ _ _ ϖ hϖ f f' D D' hP hM hN hP' hM' hN' => ?_⟩
  · exact modelInverse_of_modelProduct C _ _ _ _ _ (h₁ F₀ b n c c' c) (by cases b <;> rfl)
  · let _ : Algebra E.field E₀.Carrier :=
      ((algebraMap F₀.Carrier E₀.Carrier).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    exact modelInverse_of_modelProduct C _ _ _ _ _ (h₂ F₀ E₀ b n c c' c) rfl
  · let _ : Algebra E.field K :=
      ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    exact modelInverse_of_modelProduct C _ _ _ _ _ (h₃ F₀ m δ K ϖ hϖ f f' f)
      (by simp [ClassicalTits.Even.frame, Matrix.map_one]; rfl)
  · let _ : Algebra E.field K :=
      ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    exact modelInverse_of_modelProduct C _ _ _ _ _
      (h₄ F₀ m δ K ϖ hϖ f f' f D D' D hP hM hN hP' hM' hN' hP hM hN)
      (by simp [ClassicalTits.Even.fullFrame, Matrix.map_one]; rfl)

end Langlands.Endoscopy.GenericIntertwining
