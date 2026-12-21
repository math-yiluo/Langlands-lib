import Langlands.Representation.Aubert.General.TerminalTranspose

/-! # Right self-adjointness of the contragredient of a terminal Aubert functor -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory MeasureTheory
universe uI uG uV

namespace Langlands.Aubert.General
open SmoothRep

section Abstract
variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (F : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ G)

/-- An involutive transposition natural in the input of the form makes the
contragredient of `F` self-adjoint on the right. -/
def adjunctionOfTranspose
    (τ : ∀ {A B : SmoothRep.{0,uG,uV} ℂ G}, (F.obj A ⟶ B.contragredient) ≃ (F.obj B ⟶ A.contragredient))
    (hi : ∀ {A B : SmoothRep.{0,uG,uV} ℂ G} (f : F.obj A ⟶ B.contragredient), τ (τ f) = f)
    (hn : ∀ {A B Z : SmoothRep.{0,uG,uV} ℂ G} (a : Z ⟶ A) (f : F.obj A ⟶ B.contragredient),
      τ (F.map a ≫ f) = τ f ≫ contragredientHom a) :
    (F.op ⋙ contragredientFunctor).rightOp ⊣ F.op ⋙ contragredientFunctor := by
  have hdual {A B Z : SmoothRep.{0,uG,uV} ℂ G} (b : Z ⟶ B) (f : F.obj A ⟶ B.contragredient) :
      τ (f ≫ contragredientHom b) = F.map b ≫ τ f := by
    rw [← hi f, ← hn, hi, hi]
  refine Adjunction.mkOfHomEquiv {
    homEquiv := fun A B => {
      toFun := fun f => reverseForm (τ (reverseForm f.unop))
      invFun := fun g => (reverseForm (τ (reverseForm g))).op
      left_inv := fun f => by
        simp only [reverseForm_reverseForm, hi]
        rfl
      right_inv := fun g => by
        change reverseForm (τ (reverseForm (reverseForm (τ (reverseForm g))))) = g
        simp only [reverseForm_reverseForm, hi] }
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro A' A B a f
    change (reverseForm (τ (reverseForm f ≫ contragredientHom a))).op = _
    rw [hdual]
    rfl
  · intro A B B' f b
    change reverseForm (τ (reverseForm f.unop ≫ contragredientHom b.unop)) = _
    rw [hdual]
    rfl

end Abstract

namespace Complex
open Induction

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable (hP : Antitone P) (hU : Monotone U)
variable [∀ s, CompactSpace (LeftQuotient (P s))]
variable {A B Z : SmoothRep.{0,uG,max uI uG uV} ℂ G} {k : ℕ}

omit [Fintype ι] [∀ s, CompactSpace (LeftQuotient (P s))] in
theorem degreeMap_single (a : Z ⟶ A) (s : {s : Finset ι // s.card = k})
    (x : Term P M U h hc Z s.1) :
    degreeMap.{uI,uG,max uI uV} P M U h hc hδ hP hU a k (Pi.single s x) =
      Pi.single s (termMap P M U h hc a s.1 x) := by
  funext t
  change termMap P M U h hc a t.1 ((Pi.single s x : Degree P M U h hc Z k) t) =
    (Pi.single s (termMap P M U h hc a s.1 x) : Degree P M U h hc A k) t
  by_cases he : t = s
  · subst t
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]

theorem IsTerminalTranspose.natural
    {f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient}
    {g : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj B ⟶ A.contragredient}
    (e : IsTerminalTranspose P M U h hc hδ hP hU f g) (a : Z ⟶ A) :
    IsTerminalTranspose P M U h hc hδ hP hU
      ((terminalFunctor P M U h hc hδ hP hU k).map a ≫ f) (g ≫ contragredientHom a) := by
  unfold IsTerminalTranspose
  erw [← Category.assoc, ← (terminalProjectionNat P M U h hc hδ hP hU k).naturality a]
  intro s C z y
  have hx := degreeMap_single P M U h hc hδ hP hU a s
    (orbitSection.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) Z C z)
  have hx' := orbitSection_natural.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) Z a C z
  unfold termMap at hx
  erw [hx'] at hx
  exact (congrArg (fun v => formValue
    ((terminalProjectionNat P M U h hc hδ hP hU k).app A ≫ f) v y) hx).trans
    (e s C (hom a z) y)

variable [MeasurableSpace G] (hd : ∀ s, ∃ μ : Measure (⊤ : Subgroup G),
  ∃ E, IsNaturalIntegralDuality.{uG,max uI uG uV} (h s) (hc s) ⊤ μ E)

/-- Right self-adjointness in each degree, on all smooth representations. -/
def terminalAdjunction (k : ℕ) :
    ((terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).op ⋙
      contragredientFunctor).rightOp ⊣
    (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).op ⋙ contragredientFunctor := by
  refine adjunctionOfTranspose _ (terminalTranspose P M U h hc hδ hP hU hd k) ?_ ?_
  · intro A B f
    exact (terminalTranspose P M U h hc hδ hP hU hd k).symm_apply_apply f
  · intro A B Z a f
    exact IsTerminalTranspose.unique P M U h hc hδ hP hU
      (terminalTranspose_spec P M U h hc hδ hP hU hd _)
      (IsTerminalTranspose.natural P M U h hc hδ hP hU
        (terminalTranspose_spec P M U h hc hδ hP hU hd f) a)

end Complex
end Langlands.Aubert.General
