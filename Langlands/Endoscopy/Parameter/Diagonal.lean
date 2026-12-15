import Langlands.Endoscopy.Parameter.LocalGL

/-! # Diagonal restriction of nonarchimedean Arthur parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {N : ℕ}
  (A : ARep nonarchimedean W N)

/-- Restrict to the diagonal copy of SL₂, as in Lemma 3.1.2. -/
def diagonalL : LRep nonarchimedean W N := by
  refine ⟨A.val.comp ((MonoidHom.id _).prod (MonoidHom.snd W SL₂)),
    A.property.1.1, A.property.1.2.1, ?_⟩
  intro i j
  obtain ⟨p, hp⟩ := A.property.1.2.2 i j
  refine ⟨MvPolynomial.rename Prod.snd p, fun d => ?_⟩
  rw [MvPolynomial.eval_rename]
  have he : entries d ∘ Prod.snd = jointEntries d d := by
    funext ⟨b,x⟩
    cases b <;> rfl
  rw [he]
  exact hp d d

theorem diagonalL_apply (w : W) (d : SL₂) : (diagonalL A).val (w,d) = A.val ((w,d),d) := rfl

theorem diagonalL_tempered : TemperedL (diagonalL A) := A.property.2

/-- Use the diagonal action on the Deligne factor and the trivial Arthur action. -/
def diagonalD : ARep nonarchimedean W N := by
  refine ⟨(diagonalL A).val.comp (MonoidHom.fst _ _),
    ⟨A.property.1.1, A.property.1.2.1, ?_⟩, A.property.2⟩
  intro i j
  obtain ⟨p, hp⟩ := (diagonalL A).property.2.2 i j
  refine ⟨MvPolynomial.rename (fun x => (false,x)) p, fun d a => ?_⟩
  rw [MvPolynomial.eval_rename]
  exact hp d

/-- Use the diagonal action on the Arthur factor and the trivial Deligne action. -/
def diagonalA : ARep nonarchimedean W N := swapRep (diagonalD A)

theorem diagonalD_apply (w : W) (d a : SL₂) :
    (diagonalD A).val ((w,d),a) = A.val ((w,d),d) := rfl

theorem diagonalA_apply (w : W) (d a : SL₂) :
    (diagonalA A).val ((w,d),a) = A.val ((w,a),a) := rfl

theorem diagonalD_tempered : TemperedA (diagonalD A) := fun _ => map_one A.val

theorem diagonalA_cotempered : TemperedA (swapRep (diagonalA A)) := diagonalD_tempered A

theorem diagonalL_swap : diagonalL (swapRep A) = diagonalL A := rfl

theorem diagonalL_diagonalD : diagonalL (diagonalD A) = diagonalL A := rfl

theorem diagonalL_diagonalA : diagonalL (diagonalA A) = diagonalL A := rfl

def diagonalLClass : AClass nonarchimedean W N → LClass nonarchimedean W N :=
  Quotient.map diagonalL (by
    rintro ψ ψ' ⟨g,h⟩
    exact ⟨g, fun x => h (x,x.2)⟩)

def diagonalDClass : AClass nonarchimedean W N → AClass nonarchimedean W N :=
  Quotient.map diagonalD (by
    rintro ψ ψ' ⟨g,h⟩
    exact ⟨g, fun x => h (x.1,x.1.2)⟩)

def diagonalAClass : AClass nonarchimedean W N → AClass nonarchimedean W N :=
  swapClass ∘ diagonalDClass

theorem diagonalLClass_tempered (c : AClass nonarchimedean W N) : TemperedLClass (diagonalLClass c) :=
  Quotient.inductionOn c fun ψ => ⟨diagonalL ψ, rfl, diagonalL_tempered ψ⟩

variable [IsTopologicalGroup W] (ν : WeilNorm W)

/-- The common infinitesimal parameter of the four Arthur parameters. -/
def diagonalWeil : W →* ComplexGL N :=
  (diagonalL A).val.comp ((MonoidHom.id _).prod ν.diagonal)

theorem diagonalWeil_swap : diagonalWeil (swapRep A) ν = diagonalWeil A ν := rfl

theorem diagonalWeil_diagonalD : diagonalWeil (diagonalD A) ν = diagonalWeil A ν := rfl

theorem diagonalWeil_diagonalA : diagonalWeil (diagonalA A) ν = diagonalWeil A ν := rfl

theorem associatedHom_diagonalD : associatedHom ν (diagonalD A).val = (diagonalL A).val := rfl

theorem associatedHom_diagonalA (w : W) (d : SL₂) :
    associatedHom ν (diagonalA A).val (w,d) = diagonalWeil A ν w := rfl

theorem diagonalWeil_eq : diagonalWeil A ν =
    (associatedHom ν A.val).comp ((MonoidHom.id _).prod ν.diagonal) := rfl

end Langlands.Endoscopy.Parameter
