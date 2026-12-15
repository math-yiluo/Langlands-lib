import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestBlock

/-! # The common operator on the second block -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open _root_.MeasureTheory TraceFormula.RestrictedTensor
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

variable {I : Type} {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type} [CommGroup A] (D : RestrictedProductCocycleData K A) (S : Set I) [Finite S]

set_option hygiene false in
local notation "H" => (∀ i : S, (D.localCocycle i.val).Extension)
local notation "U" => D.liftedLevel

private def voidPlaces (I : Type) : Empty ↪ I := ⟨Empty.elim,fun i => i.elim⟩

/-- The second block included independently of all selected places. -/
def kpSecondBlock : H →* D.cocycle.Extension :=
  (D.kpBlockCover (voidPlaces I) S).comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))

theorem kpSecondBlock_eq (y : H) : D.kpSecondBlock S y =
    D.coverMap (D.restrictIn S (kpBlockMap U (voidPlaces I) S (1,y,1))) := by
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro i
  by_cases h : i ∈ S
  · rw [D.restrictIn_apply_of_mem _ h]
    rfl
  rw [D.restrictIn_apply_of_notMem _ h]
  have he : i ∉ Set.range (voidPlaces I) ∪ S := by
    rintro (⟨j,_⟩|hs)
    · exact j.elim
    exact h hs
  exact kpBlockMap.tail U _ ⟨i,he⟩

theorem kpSecondBlock_commute (y : H) (g : D.RestrictedLocalCovers) :
    Commute (D.kpSecondBlock S y) (D.coverMap (D.restrictIn Sᶜ g)) := by
  rw [D.kpSecondBlock_eq]
  exact D.commute_coverMap_restrictIn_restrictIn_compl S _ _

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]

theorem kpTestBlock_second {P : Type} [Finite P] {v : P ↪ I} (hd : ∀ p, v p ∉ S)
    {J : P → Type} [∀ p, Group (J p)] [∀ p, TopologicalSpace (J p)]
    (e : ∀ p, J p ≃ₜ* (D.localCocycle (v p)).Extension) (y : H) :
    D.kpTestBlock S e (1,y,1) = D.kpSecondBlock S y := by
  change D.coverMap (kpBlockMap U v S ((fun p => e p 1),y,1)) = _
  rw [show (fun p => e p 1) = 1 from funext fun _ => map_one _,
    kpBlockMap_second_eq U hd (w := voidPlaces I) (fun j => j.elim)]
  rfl

section
variable [Nonempty I]
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

theorem continuous_kpSecondBlock : Continuous (D.kpSecondBlock S) := by
  have hd : ∀ p, voidPlaces I p ∉ S := fun p => p.elim
  exact D.continuous_coverMap.comp ((kpBlockMap.continuous U hd).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : D.cocycle.Extension →* (E →L[ℂ] E)) (hr : ∀ g x, ‖R g x‖ = ‖x‖)
  [MeasurableSpace H] (α : Measure H)

omit [∀ i, TopologicalSpace (D.localCocycle i).Extension] in
include hr in
/-- The integrated second block operator commutes with the complementary action.
An integral identity on a subspace also identifies its restriction there. -/
theorem exists_kpSecondBlock_operator
    (hm : ∀ x, AEStronglyMeasurable (fun y => R (D.kpSecondBlock S y) x) α)
    (b : H → ℂ) (hb : Integrable b α) (W : Submodule ℂ E) (Y : W →L[ℂ] W)
    (hY : ∀ w : W, (Y w : E) = ∫ y, b y • R (D.kpSecondBlock S y) w ∂α) :
    ∃ L : E →L[ℂ] E, (∀ x, L x = ∫ y, b y • R (D.kpSecondBlock S y) x ∂α) ∧
      (∀ g, Commute L (R (D.coverMap (D.restrictIn Sᶜ g)))) ∧ L ∘L W.subtypeL = W.subtypeL ∘L Y := by
  let r := R.comp (D.kpSecondBlock S)
  have hn : ∀ g x, ‖r g x‖ = ‖x‖ := fun g => hr _
  let L := integrate α r hn hm b
  have hL : ∀ x, L x = ∫ y, b y • R (D.kpSecondBlock S y) x ∂α := by
    intro x
    rw [show L = _ from integrate_eq α r hn hm b hb, Analysis.integratedIsometricAction_apply]
    rfl
  refine ⟨L,hL,fun g => ?_,ContinuousLinearMap.ext fun w => (hL w.val).trans (hY w).symm⟩
  exact (commute_integrate α r hn hm _ (fun y => ((D.kpSecondBlock_commute S y g).map R).symm) b).symm

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
