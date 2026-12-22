import Langlands.Endoscopy.CoTempered.StarEquation
import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder
import Langlands.Endoscopy.Parameter.ArthurBlocksProof

/-! # A GL block with trivial Deligne factor in the Jacquet comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Matrix
open scoped Classical
universe u

/-- The original and conjugated Weil factors of the GL block with their
specialization to the Artin parameter. -/
structure JacquetGL (X : StarFactors.{u}) where
  σ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h
  τ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h
  weil : σ.val.comp (MonoidHom.inl _ SL₂) = X.ρ
  trivial : ∀ d : SL₂, σ.val (1,d) = 1
  conjugate : τ = match X.lift with
    | none => σ
    | some s => s.conjugateL σ
  first : ∀ d : SL₂, τ.val (1,d) = 1
  gl : InitialGLShape X.F X.E (associatedArtinRep X.conjugateGL) τ X.b

namespace JacquetGL
variable {X : StarFactors.{u}}

private theorem one (t : SL₂) (i j : Fin ((1 : ℕ+) : ℕ)) :
    GlobalGL.arthurEntry 1 t i j = 1 := by
  change Fin 1 at i j
  fin_cases i
  fin_cases j
  simp [GlobalGL.arthurEntry]

private theorem deligne_entry (ha : X.a.val = 1) (w : weilSubgroup X.F X.E) (d : SL₂)
    (i j : Fin X.h) (l m : Fin X.a) :
    (X.δ.val (w,d)).val (finProdFinEquiv (i,l)) (finProdFinEquiv (j,m)) = (X.ρ w).val i j := by
  rw [X.deligne]
  have h : ∀ a : ℕ+, a.val = 1 → ∀ l m : Fin a, GlobalGL.arthurEntry a d l m = 1 := by
    intro a h
    obtain rfl : a = 1 := Subtype.ext h
    exact one d
  rw [h _ ha, mul_one]

private theorem restrict {n : ℕ} (A : LRep nonarchimedean (weilSubgroup X.F X.E) n)
    (h : n = X.h.val) (he : ∀ w d (i j : Fin X.h),
      (A.val (w,d)).val (Fin.cast h.symm i) (Fin.cast h.symm j) = (X.ρ w).val i j) :
    ∃ σ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h, ∀ w d, σ.val (w,d) = X.ρ w := by
  subst n
  refine ⟨A,fun w d => Units.ext ?_⟩
  ext i j
  exact he w d i j

private theorem pure (ha : X.a.val = 1) :
    ∃ σ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h, ∀ w d, σ.val (w,d) = X.ρ w := by
  have h : X.h.val * X.a.val = X.h.val := by rw [ha,mul_one]
  apply restrict X.δ h
  let l : Fin X.a := ⟨0,X.a.property⟩
  have hi (i : Fin X.h) : Fin.cast h.symm i = finProdFinEquiv (i,l) := by
    apply Fin.ext
    change i.val = l.val + X.a.val * i.val
    simp [l,ha]
  intro w d i j
  rw [hi,hi,deligne_entry ha]

private def move (X : StarFactors.{u}) (w : weilSubgroup X.F X.E) :=
  match X.lift with
  | none => w
  | some s => s.action w

private theorem entry (ha : X.a.val = 1) (t : weilSubgroup X.F X.E × SL₂)
    (i j : Fin X.h) (l m : Fin X.a) (r s : Fin X.b) :
    ((associatedArtinRep X.conjugateGL).val t).val
      (finProdFinEquiv (finProdFinEquiv (i,l),r)) (finProdFinEquiv (finProdFinEquiv (j,m),s)) =
      (X.ρ (move X t.1)).val i j *
        (if r = s then ((artinNorm X.F X.E).half t.1 : ℂ) ^
          ((X.b.val : ℤ) - 1 - 2 * (s : ℕ)) else 0) := by
  have ht : (associatedArtinRep X.conjugateGL).val t =
      X.gl.val ((move X t.1,t.2),(artinNorm X.F X.E).diagonal t.1) := by
    unfold StarFactors.conjugateGL move
    cases X.lift <;> rfl
  rw [ht]
  refine (X.arthur (move X t.1,t.2) ((artinNorm X.F X.E).diagonal t.1)
    (finProdFinEquiv (i,l)) (finProdFinEquiv (j,m)) r s).trans ?_
  erw [deligne_entry ha,ArthurBlocks.arthurEntry_diagonal]

private theorem shape (ha : X.a.val = 1) (τ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h)
    (ht : ∀ w, τ.val (w,1) = X.ρ (move X w)) :
    InitialGLShape X.F X.E (associatedArtinRep X.conjugateGL) τ X.b := by
  let f := finCongr ha.symm
  let e : (Σ _ : Fin X.b, Fin X.h × Fin 1) ≃ Fin (X.h.val * X.a.val * X.b.val) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl _) f).trans finProdFinEquiv)
        (Equiv.refl _)).trans finProdFinEquiv))
  refine ⟨e,1,fun t => ?_⟩
  rw [Units.val_one,Matrix.one_mul,Matrix.mul_one]
  ext x y
  obtain ⟨⟨r,i,l⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨s,j,m⟩,rfl⟩ := e.surjective y
  erw [reindex_apply,submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]
  refine (entry ha t i j (f l) (f m) r s).trans ?_
  unfold blockFamily
  by_cases h : r = s
  · subst s
    erw [ite_eq_left rfl,blockDiagonal'_apply_eq,blockEntry,ht,one,mul_one]
  · erw [ite_eq_right h,mul_zero,blockDiagonal'_apply_ne _ _ _ h]

/-- Specialize the two tensor formulas when the Deligne length is one. -/
def ofOne (ha : X.a.val = 1) : JacquetGL X := by
  let σ := (pure ha).choose
  have hs : ∀ w d, σ.val (w,d) = X.ρ w := (pure ha).choose_spec
  let τ := match X.lift with
    | none => σ
    | some s => s.conjugateL σ
  have ht (w d) : τ.val (w,d) = X.ρ (move X w) := by
    unfold τ move
    cases X.lift with
    | none => exact hs w d
    | some s => exact hs (s.action w) d
  refine ⟨σ,τ,MonoidHom.ext (fun w => hs w 1),fun d => (hs 1 d).trans (map_one _),
    rfl,?_,shape ha τ (fun w => ht w 1)⟩
  intro d
  have h : move X 1 = 1 := by unfold move; cases X.lift <;> simp
  rw [ht,h,map_one]

end JacquetGL
end Langlands.Endoscopy.CoTempered
