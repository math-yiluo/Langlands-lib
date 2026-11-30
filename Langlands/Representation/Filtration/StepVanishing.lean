import Langlands.Representation.Filtration.Definitions

/-! # Maps out of a filtered representation that vanish on graded pieces

For a finite natural filtration `s` of a functor `F` with values in representations, and an
object `X`, a map `h : F X → W` that kills a step `F_j X` descends to the graded piece
`F_{j+1} X / F_j X`. If every map from the graded pieces below a step `t` to `W` vanishes, every
`h` kills `F_t X`; if every map from the graded pieces from `t` on vanishes, a map killing
`F_t X` is zero.
-/

open CategoryTheory

namespace Langlands

universe uR uG uV uC vC

namespace RepFunctorFiltration

variable {R : Type uR} {G : Type uG} [CommRing R] [Monoid G]
  {C : Type uC} [Category.{vC} C] {F : C ⥤ Rep.{uV} R G} {n : ℕ}

/-- A map `h : F X → W` kills the `t`th step of the filtration at `X`. -/
def Kills (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G} (h : F.obj X ⟶ W)
    (t : Fin (n + 1)) : Prop :=
  ∀ v ∈ (s.step t).obj X, h.hom v = 0

/-- A map killing the step `F_j X` descends to the graded piece `F_{j+1} X / F_j X`. -/
def descendGraded (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G}
    (h : F.obj X ⟶ W) (j : Fin n) (hh : s.Kills X h j.castSucc) :
    (s.graded j).obj X ⟶ W :=
  ConcreteCategory.ofHom (C := Rep.{uV} R G)
    { toLinearMap := Submodule.liftQ _
        (h.hom.toLinearMap ∘ₗ ((s.step j.succ).obj X).toSubmodule.subtype)
        (fun v hv => hh _ hv)
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
        change h.hom ((F.obj X).ρ g v.1) = W.ρ g (h.hom v.1)
        exact Rep.hom_comm_apply h g v.1 }

@[simp]
theorem descendGraded_projection (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G}
    (h : F.obj X ⟶ W) (j : Fin n) (hh : s.Kills X h j.castSucc)
    (v : (s.step j.succ).representation X) :
    (s.descendGraded X h j hh).hom
        (((s.step j.castSucc).quotientProjection (s.step j.succ) X).hom v) = h.hom v.1 :=
  rfl

/-- If the descended map vanishes, `h` kills the next step. -/
theorem kills_succ_of_descendGraded_eq_zero (s : RepFunctorFiltration F n) (X : C)
    {W : Rep.{uV} R G} (h : F.obj X ⟶ W) (j : Fin n) (hh : s.Kills X h j.castSucc)
    (h0 : s.descendGraded X h j hh = 0) : s.Kills X h j.succ := by
  intro v hv
  have h1 := congrArg (fun f : (s.graded j).obj X ⟶ W => f.hom
    (((s.step j.castSucc).quotientProjection (s.step j.succ) X).hom ⟨v, hv⟩)) h0
  simp only [Rep.zero_hom] at h1
  exact h1

/-- Every map kills the zeroth step. -/
theorem kills_zero (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G}
    (h : F.obj X ⟶ W) : s.Kills X h 0 := by
  intro v hv
  rw [s.zero X] at hv
  have hv0 : v = 0 := (Submodule.mem_bot R).1 hv
  rw [hv0, map_zero]

/-- A map killing the last step is zero. -/
theorem eq_zero_of_kills_last (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G}
    (h : F.obj X ⟶ W) (hh : s.Kills X h (Fin.last n)) : h = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ (s.step (Fin.last n)).obj X := by
    rw [s.top X]
    exact Submodule.mem_top
  exact hh v hv

/-- If every map from the graded pieces below step `t` to `W` vanishes, every map
`F X → W` kills `F_t X`. -/
theorem kills_of_graded_below (s : RepFunctorFiltration F n) (X : C) {W : Rep.{uV} R G}
    (h : F.obj X ⟶ W) (t : Fin (n + 1))
    (hv : ∀ j : Fin n, j.castSucc < t → ∀ f : (s.graded j).obj X ⟶ W, f = 0) :
    s.Kills X h t := by
  induction t using Fin.induction with
  | zero => exact s.kills_zero X h
  | succ j ih =>
    have hj : s.Kills X h j.castSucc :=
      ih fun j' hj' f => hv j' (lt_trans hj' Fin.castSucc_lt_succ) f
    exact s.kills_succ_of_descendGraded_eq_zero X h j hj
      (hv j Fin.castSucc_lt_succ _)

/-- If every map from the graded pieces from step `t` on to `W` vanishes, a map
`F X → W` killing `F_t X` is zero. -/
theorem eq_zero_of_kills_of_graded_above (s : RepFunctorFiltration F n) (X : C)
    {W : Rep.{uV} R G} (h : F.obj X ⟶ W) (t : Fin (n + 1)) (ht : s.Kills X h t)
    (hv : ∀ j : Fin n, t ≤ j.castSucc → ∀ f : (s.graded j).obj X ⟶ W, f = 0) :
    h = 0 := by
  have key : ∀ t' : Fin (n + 1), t ≤ t' → s.Kills X h t' := by
    intro t'
    induction t' using Fin.induction with
    | zero =>
      intro h0
      have : t = 0 := le_antisymm h0 (Fin.zero_le _)
      exact this ▸ ht
    | succ j ih =>
      intro hle
      by_cases hc : t ≤ j.castSucc
      · exact s.kills_succ_of_descendGraded_eq_zero X h j (ih hc) (hv j hc _)
      · have : t = j.succ := by
          apply le_antisymm hle
          rw [not_le] at hc
          exact Fin.castSucc_lt_iff_succ_le.mp hc
        exact this ▸ ht
  exact s.eq_zero_of_kills_last X h (key _ (Fin.le_last t))

/-- Vanishing of maps out of a graded piece transfers along an isomorphism of functors. -/
theorem graded_hom_eq_zero_of_iso (s : RepFunctorFiltration F n) (j : Fin n)
    {P : C ⥤ Rep.{uV} R G} (θ : s.graded j ≅ P) (X : C) {W : Rep.{uV} R G}
    (hP : ∀ f : P.obj X ⟶ W, f = 0) (f : (s.graded j).obj X ⟶ W) : f = 0 := by
  have : f = θ.hom.app X ≫ θ.inv.app X ≫ f := by
    rw [← Category.assoc, ← NatTrans.comp_app, θ.hom_inv_id, NatTrans.id_app,
      Category.id_comp]
  rw [this, hP (θ.inv.app X ≫ f), Limits.comp_zero]

end RepFunctorFiltration

end Langlands
