import Langlands.Endoscopy.CoTempered.MixedTableScope

/-! # Reading the two standard module supports in one classical family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedEndpoint Finsupp
open scoped Classical
universe u g r i o w t v k f
namespace MixedTableScope
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {x y : Key K}

private theorem Within.trans {Q : Type t} {G H J : Index Q} (h : Within G H) (e : Within H J) :
    Within G J := by
  refine ⟨?_,h.2.trans e.2⟩
  have h₁ := h.1
  have e₁ := e.1
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem shared {Q : Type t} {G H J : Index Q} (h : Within G H) (e : Within G J) :
    H.SameFamily J := by
  have h₁ := h.1
  have e₁ := e.1
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem stable {E : Type f} [Field E] [TopologicalSpace E]
    {D : TableJacquetData.{t,v,k,i,g,r,o,w,f} B E W} {G : Index (Quadratic V)}
    (actual : D.Actual T.jac) (step : ∀ H m H', D.levi H m H' ≠ none → Within (B.index H) (B.index H'))
    (π τ : TableOcc B) (b : W) (d : ℕ) (h : Within G π.key.G)
    (e : T.system.deriv b d π = some τ) : Within G τ.key.G := by
  have he := (T.spectrum.single_eq_some_iff b d π _ τ).mp e
  have hn : T.spectrum.power b d π ((T.spectrum.param π).count (b,d))
      (T.spectrum.code τ) ≠ 0 := by
    erw [he, single_eq_same]
    exact Nat.factorial_ne_zero _
  have path := actual.reaches b d π.code _ τ.code hn
  have keep (n : ℕ) (M : B.C.G) (route : D.Reaches b π.code.1 n M) : Within G (B.index M) := by
    induction n generalizing M with
    | zero =>
      change (B.P π.key).group = M at route
      rw [← route,B.group_eq]
      exact h
    | succ n ih =>
      obtain ⟨J,prior,last⟩ := route
      exact (ih J prior).trans (step _ _ _ last)
  rw [← B.group_eq τ.key]
  exact keep _ _ path

private theorem coefficient {E : MixedTable.Fiber T.L x} {F : MixedHead.Family B x y}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)} (h : Agrees (T := T) E F I) (j : (B.packet x).Occ)
    (π : B.S.Irr (B.P y).group) :
    (I (atom (E.occ j).code) ⟨(B.P y).group,π⟩ ≠ 0 ↔ (F.standard j).factors π.val ≠ 0) := by
  have e := DFunLike.congr_fun (h j) (tableFiber B (B.P y).group π)
  rw [mapRange_apply,embDomain_apply_self,← mapDomain_apply_of_injective Subtype.val_injective,
    F.factors,mapRange_apply] at e
  change (I (atom (E.occ j).code) (tableFiber B (B.P y).group π) ≠ 0 ↔ _)
  rw [← Nat.cast_ne_zero (R := ℂ),e,Int.cast_ne_zero]

end MixedTableScope
open MixedTableScope

set_option maxHeartbeats 1400000 in
theorem mixedTableScope : MixedTableScopeStatement.{u,g,r,i,o,w,t,v,k,f} := by
  intro sep V _ _ K B W _ T E _ _ D G actual step F base basis cat pres labels
  let A : MixedTail.Scope T.spectrum := {
    mem := fun π => Within G π.key.G
    closed := fun π τ b d h _ e => stable actual step π τ b d h e }
  have fiber : ∀ {x : Key K} (P : MixedTable.Fiber T.L x) (j : (B.packet x).Occ),
      A.mem (P.occ j) → ∀ τ : TableOcc B, A.mem τ → τ.param T.L = (P.occ j).param T.L →
      ∃ i, τ = P.occ i := by
    intro x P j hj τ ht he
    obtain ⟨e,⟨l⟩⟩ := labels τ
    obtain ⟨e',⟨l'⟩⟩ := labels (P.occ j)
    have eq : τ.key = x := (sep T.L τ (P.occ j) cat (pres _) (pres _) l l' (shared ht hj) he).1
    rcases τ with ⟨y,_,_,k⟩
    change y = x at eq
    subst y
    exact ⟨k,rfl⟩
  refine ⟨A,fun _ => Iff.rfl,fiber,fun P Q I h j π => (coefficient h j π).mpr,?_⟩
  intro x y P Q I h j hj support τ he z hz
  obtain ⟨k,rfl⟩ := fiber P j hj τ (support τ z hz) he
  have hn : ((I (atom (P.occ k).code)).mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero) z ≠ 0 := by
    rw [mapRange_apply]
    exact Nat.cast_ne_zero.mpr hz
  rw [h k] at hn
  have mem : z ∈ Set.range (tableFiber B (B.P y).group) := by
    by_contra bad
    exact hn (embDomain_of_notMem_range _ _ _ bad)
  obtain ⟨π,rfl⟩ := mem
  exact ⟨k,π,rfl,rfl,(coefficient h k π).mp hz⟩

end Langlands.Endoscopy.CoTempered
