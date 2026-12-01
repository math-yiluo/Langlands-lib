import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Action.Limits

/-! # Natural multiples of stagewise trace maps -/

noncomputable section

namespace Langlands.CategoryTheory.StagewiseTrace

open _root_.CategoryTheory _root_.CategoryTheory.Limits

variable {J C : Type*} [Category J] [Category C] [Preadditive C]
  {P Q : J ⥤ C} (res : P ⟶ Q) (S : Q ⟶ Q) (t : ∀ j, Q.obj j ⟶ P.obj j) (a M : ℕ)

/-- If `res ≫ t = M` and `a • (t ≫ res) = S` at every stage, for natural transformations `res`
and `S`, then `(a * M) • t` is natural. -/
theorem naturality (h1 : ∀ j, res.app j ≫ t j = M • 𝟙 _)
    (h2 : ∀ j, a • (t j ≫ res.app j) = S.app j) {j j' : J} (κ : j ⟶ j') :
    Q.map κ ≫ ((a * M) • t j') = ((a * M) • t j) ≫ P.map κ := by
  set D := Q.map κ ≫ t j' - t j ≫ P.map κ with hD
  have e1 : a • (Q.map κ ≫ t j' ≫ res.app j') = Q.map κ ≫ S.app j' := by
    rw [← h2, Preadditive.comp_nsmul]
  have e2 : a • (t j ≫ P.map κ ≫ res.app j') = S.app j ≫ Q.map κ := by
    rw [res.naturality κ, ← h2, Preadditive.nsmul_comp, Category.assoc]
  have hres : a • (D ≫ res.app j') = 0 := by
    rw [hD, Preadditive.sub_comp, smul_sub, Category.assoc, Category.assoc, e1, e2,
      S.naturality κ, sub_self]
  have hM : D ≫ res.app j' ≫ t j' = M • D := by
    rw [h1, Preadditive.comp_nsmul, Category.comp_id]
  have hzero : (a * M) • D = 0 := by
    rw [mul_smul, ← hM, ← Category.assoc, ← Preadditive.nsmul_comp, hres, zero_comp]
  rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, ← sub_eq_zero, ← smul_sub]
  exact hzero

/-- The natural transformation `(a * M) • t`. -/
@[simps]
def natTrans (h1 : ∀ j, res.app j ≫ t j = M • 𝟙 _)
    (h2 : ∀ j, a • (t j ≫ res.app j) = S.app j) : Q ⟶ P where
  app j := (a * M) • t j
  naturality _ _ κ := StagewiseTrace.naturality res S t a M h1 h2 κ

theorem res_comp_natTrans (h1 : ∀ j, res.app j ≫ t j = M • 𝟙 _)
    (h2 : ∀ j, a • (t j ≫ res.app j) = S.app j) :
    res ≫ natTrans res S t a M h1 h2 = (a * M * M) • 𝟙 P := by
  ext j
  rw [NatTrans.comp_app, natTrans_app, Preadditive.comp_nsmul, h1, NatTrans.app_nsmul,
    NatTrans.id_app, smul_smul]

theorem natTrans_comp_res (h1 : ∀ j, res.app j ≫ t j = M • 𝟙 _)
    (h2 : ∀ j, a • (t j ≫ res.app j) = S.app j) :
    natTrans res S t a M h1 h2 ≫ res = M • S := by
  ext j
  rw [NatTrans.comp_app, natTrans_app, Preadditive.nsmul_comp, NatTrans.app_nsmul, ← h2,
    smul_smul, mul_comm M a]

/-- The limit functor of a preadditive category is additive. -/
theorem lim_additive {J C : Type*} [Category J] [Category C] [Preadditive C]
    [HasLimitsOfShape J C] : (lim : (J ⥤ C) ⥤ C).Additive where
  map_add {F G α β} := by
    apply limit.hom_ext
    intro j
    rw [limit.map_π, Preadditive.add_comp, limit.map_π, limit.map_π, NatTrans.app_add,
      Preadditive.comp_add]

/-! ## Traces between diagrams of actions -/

section Action

variable {J V G ι : Type*} [Category J] [Category V] [Preadditive V] [Monoid G] [Fintype ι]
  {P Q : J ⥤ Action V G} (res : P ⟶ Q) (σ : ι → (Q ⟶ Q))
  (t : ∀ j, (Q.obj j).V ⟶ (P.obj j).V) (a M : ℕ)

/-- The natural endomorphism `a • ∑ᵢ σᵢ` of the diagram of underlying objects of `Q`. -/
def actionSum : Q ⋙ Action.forget V G ⟶ Q ⋙ Action.forget V G :=
  a • ∑ i, Functor.whiskerRight (σ i) (Action.forget V G)

theorem actionSum_app (j : J) :
    (actionSum σ a).app j = a • ∑ i, ((σ i).app j).hom := by
  rw [actionSum, NatTrans.app_nsmul, NatTrans.app_sum]
  rfl

variable (h1 : ∀ j, (res.app j).hom ≫ t j = M • 𝟙 (P.obj j).V)
  (h2 : ∀ j, a • (t j ≫ (res.app j).hom) = a • ∑ i, ((σ i).app j).hom)

/-- The natural transformation `(a * M) • t` between the diagrams of underlying objects, for
stagewise maps `t` with `res ≫ t = M` and `a • (t ≫ res) = a • ∑ᵢ σᵢ`. -/
def actionNatTrans : Q ⋙ Action.forget V G ⟶ P ⋙ Action.forget V G :=
  natTrans (Functor.whiskerRight res (Action.forget V G)) (actionSum σ a) t a M h1
    (fun j => (h2 j).trans (actionSum_app σ a j).symm)

theorem actionNatTrans_app (j : J) :
    (actionNatTrans res σ t a M h1 h2).app j = (a * M) • t j :=
  rfl

theorem whiskerRight_comp_actionNatTrans :
    Functor.whiskerRight res (Action.forget V G) ≫ actionNatTrans res σ t a M h1 h2 =
      (a * M * M) • 𝟙 _ :=
  res_comp_natTrans _ _ _ _ _ _ _

theorem actionNatTrans_comp_whiskerRight :
    actionNatTrans res σ t a M h1 h2 ≫ Functor.whiskerRight res (Action.forget V G) =
      M • actionSum σ a :=
  natTrans_comp_res _ _ _ _ _ _ _

/-! ### The trace between the limits -/

variable [HasLimitsOfShape J V]

omit [Preadditive V] in
/-- The underlying map of the limit of a morphism of diagrams of actions is the limit of the
underlying maps, through the identifications of the underlying objects of the limits. -/
theorem forget_map_lim_map {F F' : J ⥤ Action V G} (τ : F ⟶ F') :
    (Action.forget V G).map (lim.map τ) =
      (preservesLimitIso (Action.forget V G) F).hom ≫
        lim.map (Functor.whiskerRight τ (Action.forget V G)) ≫
          (preservesLimitIso (Action.forget V G) F').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (preservesLimitNatIso (Action.forget V G)).hom.naturality τ

/-- The trace between the underlying objects of the limits of `Q` and `P`: the limit of
`actionNatTrans`. -/
def limitTrace : (lim.obj Q).V ⟶ (lim.obj P).V :=
  (preservesLimitIso (Action.forget V G) Q).hom ≫ lim.map (actionNatTrans res σ t a M h1 h2) ≫
    (preservesLimitIso (Action.forget V G) P).inv

/-- The limit of `res` followed by the trace is `a * M * M`. -/
theorem lim_map_hom_comp_limitTrace :
    (lim.map res).hom ≫ limitTrace res σ t a M h1 h2 = (a * M * M) • 𝟙 (lim.obj P).V := by
  have := lim_additive (J := J) (C := V)
  change (Action.forget V G).map (lim.map res) ≫ limitTrace res σ t a M h1 h2 = _
  rw [forget_map_lim_map, limitTrace, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, whiskerRight_comp_actionNatTrans, Functor.map_nsmul,
    _root_.CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Iso.hom_inv_id]
  rfl

/-- The trace followed by the limit of `res` is `M * a` times the sum of the limits of the
`σᵢ`. -/
theorem limitTrace_comp_lim_map_hom :
    limitTrace res σ t a M h1 h2 ≫ (lim.map res).hom = (M * a) • ∑ i, (lim.map (σ i)).hom := by
  have := lim_additive (J := J) (C := V)
  change limitTrace res σ t a M h1 h2 ≫ (Action.forget V G).map (lim.map res) =
    (M * a) • ∑ i, (Action.forget V G).map (lim.map (σ i))
  rw [forget_map_lim_map, limitTrace, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, actionNatTrans_comp_whiskerRight, actionSum, Functor.map_nsmul,
    Functor.map_nsmul, Functor.map_sum, mul_smul]
  simp only [forget_map_lim_map, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Preadditive.sum_comp, Preadditive.comp_sum]

end Action

end Langlands.CategoryTheory.StagewiseTrace
