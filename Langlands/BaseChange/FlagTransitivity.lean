import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

namespace Langlands.BaseChange

universe u v w

open Module

section

variable {K : Type u} [Field K] {V : Type v} {W : Type w}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem exists_linearEquiv_extending [FiniteDimensional K V] [FiniteDimensional K W]
    (hVW : finrank K V = finrank K W)
    {P : Submodule K V} {Q : Submodule K W} (f : P ≃ₗ[K] Q) :
    ∃ e : V ≃ₗ[K] W, ∀ x : P, e x = f x := by
  obtain ⟨P', hP'⟩ := P.exists_isCompl
  obtain ⟨Q', hQ'⟩ := Q.exists_isCompl
  let eP := P.prodEquivOfIsCompl P' hP'
  let eQ := Q.prodEquivOfIsCompl Q' hQ'
  have hP := eP.finrank_eq
  have hQ := eQ.finrank_eq
  rw [finrank_prod] at hP hQ
  have h := f.finrank_eq
  let f' : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' (by omega)
  refine ⟨eP.symm.trans ((f.prodCongr f').trans eQ), ?_⟩
  intro x
  change eQ (f.prodCongr f' (eP.symm x)) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply, map_zero]
  simp [eQ]

private theorem map_eq_of_restriction
    {P A : Submodule K V} {Q B : Submodule K W} (hAP : A ≤ P) (hBQ : B ≤ Q)
    (f : P ≃ₗ[K] Q) (e : V ≃ₗ[K] W) (he : ∀ x : P, e x = f x)
    (h : (A.comap P.subtype).map f.toLinearMap = B.comap Q.subtype) :
    A.map e.toLinearMap = B := by
  have hcomp : e.toLinearMap.comp P.subtype = Q.subtype.comp f.toLinearMap :=
    LinearMap.ext fun x => he x
  have hA : (A.comap P.subtype).map P.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hAP]
  calc
    A.map e.toLinearMap = ((A.comap P.subtype).map P.subtype).map e.toLinearMap := by rw [hA]
    _ = ((A.comap P.subtype).map f.toLinearMap).map Q.subtype := by
      rw [← Submodule.map_comp, ← Submodule.map_comp, hcomp]
    _ = B := by rw [h, Submodule.map_comap_subtype, inf_eq_right.mpr hBQ]

end

/-- Two finite flags with the same dimensions are related by a linear equivalence. -/
def FlagTransitivityStatement : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (n : ℕ) (F : Fin n → Submodule K V) (G : Fin n → Submodule K W),
    finrank K V = finrank K W → Monotone F → Monotone G →
    (∀ i, finrank K (F i) = finrank K (G i)) →
      ∃ e : V ≃ₗ[K] W, ∀ i, (F i).map e.toLinearMap = G i

/-- Match the flags inside their last steps, then extend over complements. -/
theorem flagTransitivity : FlagTransitivityStatement.{u, v, w} := by
  intro K _ V _ _ _ W _ _ _ n
  induction n generalizing V W with
  | zero =>
      intro F G hd _ _ _
      exact ⟨LinearEquiv.ofFinrankEq V W hd, fun i => i.elim0⟩
  | succ n ih =>
      intro F G hd hF hG hrank
      let P := F (Fin.last n)
      let Q := G (Fin.last n)
      let F' (i : Fin n) : Submodule K P := (F i.castSucc).comap P.subtype
      let G' (i : Fin n) : Submodule K Q := (G i.castSucc).comap Q.subtype
      have hFle (i : Fin n) : F i.castSucc ≤ P := hF (Fin.le_last _)
      have hGle (i : Fin n) : G i.castSucc ≤ Q := hG (Fin.le_last _)
      have h' (i : Fin n) : finrank K (F' i) = finrank K (G' i) :=
        (Submodule.comapSubtypeEquivOfLe (hFle i)).finrank_eq.trans
          ((hrank i.castSucc).trans (Submodule.comapSubtypeEquivOfLe (hGle i)).finrank_eq.symm)
      obtain ⟨f, hf⟩ := ih P Q F' G' (hrank (Fin.last n))
        (fun _ _ hij => Submodule.comap_mono (hF (by simpa using hij)))
        (fun _ _ hij => Submodule.comap_mono (hG (by simpa using hij))) h'
      obtain ⟨e, he⟩ := exists_linearEquiv_extending hd f
      refine ⟨e, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · apply map_eq_of_restriction (P := P) (Q := Q) le_rfl le_rfl f e he
        have hP : P.comap P.subtype = ⊤ := by ext x; simp
        have hQ : Q.comap Q.subtype = ⊤ := by ext x; simp
        rw [hP, hQ, Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective]
      · exact map_eq_of_restriction (hFle j) (hGle j) f e he (hf j)

end Langlands.BaseChange
