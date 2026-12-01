import Langlands.AlgebraicGeometry.AffineCechDeRhamChernReduction
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroChernComparison

/-! # Corrected Chern pullbacks along two reduced morphisms with isomorphic pullbacks -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply inter_le_comp)
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth g] [IsSeparated f] (I : Ideal R) (hI : I * I = ⊥)
  (m₁ m₂ : quotientReduction f I ⟶ Y)
  (hm₁ : m₁ ≫ g = quotientReductionMap f I ≫ f) (hm₂ : m₂ ≫ g = quotientReductionMap f I ≫ f)
  (β₁ β₂ : U.I₀ → V.I₀)
  (hβ₁ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m₁ ⁻¹ᵁ coverOpens V (β₁ i))
  (hβ₂ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m₂ ⁻¹ᵁ coverOpens V (β₂ i))
  {LY : LineBundle Y}
  (α : (Scheme.Modules.pullback m₁).obj LY.obj ≅ (Scheme.Modules.pullback m₂).obj LY.obj)
  (eY : CoverTrivialization V LY)

local notation "r" => quotientReductionMap f I

omit [Smooth g] [IsSeparated f] in
include hI in
private lemma reductionUnits_surjective' (W : X.Opens) (hW : IsAffineOpen W) :
    Function.Surjective (Units.map ((r).appLE W (r ⁻¹ᵁ W) le_rfl).hom.toMonoidHom) := by
  obtain ⟨hs, hk⟩ := quotientReductionMap_appLE f I W hW
  apply NilpotentUnitReduction.unitsMap_surjective _ hs
  refine ⟨2, ?_⟩
  rw [hk]
  change (I.map (Scheme.TwoAffineOpenCover.algebraOfHom f W).algebraMap) ^ 2 = ⊥
  rw [pow_two, ← Ideal.map_mul, hI, Ideal.map_bot]

include hI in
private lemma red_pulledTransition (m : quotientReduction f I ⟶ Y)
    (hm : m ≫ g = quotientReductionMap f I ≫ f) (β : U.I₀ → V.I₀)
    (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m ⁻¹ᵁ coverOpens V (β i))
    (τ : Fin 2 → U.I₀) :
    Units.map ((r).appLE (inter (coverOpens U) τ) (r ⁻¹ᵁ inter (coverOpens U) τ) le_rfl).hom.toMonoidHom
        ((localPullbacksOfReduction f I hI m hm β hβ).pulledTransition eY τ 0 0 1) =
      LocalFrame.transition ((eY (β (τ 0))).pullbackOn m (hβ (τ 0)))
        ((eY (β (τ 1))).pullbackOn m (hβ (τ 1)))
        ((r).preimage_mono (inter_le_apply τ 0)) ((r).preimage_mono (inter_le_apply τ 1)) := by
  let W := inter (coverOpens U) τ
  let Z := inter (coverOpens V) (β ∘ τ)
  let W' := r ⁻¹ᵁ W
  have e : W' ≤ m ⁻¹ᵁ Z := by
    intro x hx
    exact (Cech.mem_inter (β ∘ τ) _).2 fun j =>
      hβ (τ j) ((Cech.mem_inter τ _).1 hx j)
  rw [LocalFrame.transition_pullbackOn m (eY (β (τ 0))) (eY (β (τ 1)))
    (inter_le_apply (β ∘ τ) 0) (inter_le_apply (β ∘ τ) 1) (hβ (τ 0)) (hβ (τ 1))
    ((r).preimage_mono (inter_le_apply τ 0)) ((r).preimage_mono (inter_le_apply τ 1)) e]
  apply Units.ext
  change ((r).appLE W W' le_rfl).hom ((localPullbacksOfReduction f I hI m hm β hβ).sections τ 0
      (tupleTransition eY eY (β ∘ τ) 0 1).val) =
    (m.appLE Z W' e).hom (tupleTransition eY eY (β ∘ τ) 0 1).val
  exact localPullbacksOfReduction_reduce_sections f I hI m hm β hβ τ 0 _ e

omit [Smooth g] [IsSeparated f] in
private lemma red_restrict (i : U.I₀) {W : X.Opens} (hW : W ≤ coverOpens U i)
    (x : Γ(X, coverOpens U i)) :
    ((r).appLE W (r ⁻¹ᵁ W) le_rfl).hom ((X.presheaf.map (homOfLE hW).op).hom x) =
      ((quotientReduction f I).presheaf.map (homOfLE ((r).preimage_mono hW)).op).hom
        (((r).appLE (coverOpens U i) (r ⁻¹ᵁ coverOpens U i) le_rfl).hom x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

include hI α in
/-- If two reduced morphisms pull back a line bundle to isomorphic bundles on the
reduction, chart units lifting the ratio of the two induced frames make the two
systems of pulled-back transitions congruent. -/
theorem exists_congruentPullbackPair_of_pullbackIso :
    ∃ w : ∀ τ : Fin 1 → U.I₀, (tupleSections f U τ)ˣ,
      LocalPullbacks.CongruentPullbackPair (localPullbacksOfReduction f I hI m₁ hm₁ β₁ hβ₁)
        (localPullbacksOfReduction f I hI m₂ hm₂ β₂ hβ₂) eY w := by
  let F₁ (i : U.I₀) := (eY (β₁ i)).pullbackOn m₁ (hβ₁ i)
  let F₂ (i : U.I₀) : LocalFrame ((LineBundle.pullback m₁).obj LY) (r ⁻¹ᵁ coverOpens U i) :=
    ((eY (β₂ i)).pullbackOn m₂ (hβ₂ i)).mapIso (M := (LineBundle.pullback m₁).obj LY) α.symm
  have hLift (i : U.I₀) : ∃ a : Γ(X, coverOpens U i)ˣ,
      Units.map ((r).appLE (coverOpens U i) (r ⁻¹ᵁ coverOpens U i) le_rfl).hom.toMonoidHom a =
        LocalFrame.transition (F₁ i) (F₂ i) le_rfl le_rfl :=
    reductionUnits_surjective' I hI (coverOpens U i) (isAffineOpen_opensRange (U.f i)) _
  choose a ha using hLift
  let w : ∀ τ : Fin 1 → U.I₀, (tupleSections f U τ)ˣ := fun τ =>
    Units.map (X.presheaf.map (homOfLE (inter_le_apply τ 0)).op).hom.toMonoidHom (a (τ 0))
  refine ⟨w, fun τ => ?_⟩
  let W := inter (coverOpens U) τ
  let W' := r ⁻¹ᵁ W
  let red := ((r).appLE W W' le_rfl).hom
  have b (j : Fin 2) : W' ≤ r ⁻¹ᵁ coverOpens U (τ j) := (r).preimage_mono (inter_le_apply τ j)
  have hc (j : Fin 2) : Units.map red.toMonoidHom (LocalPullbacks.chartUnitAt w τ j) =
      LocalFrame.transition (F₁ (τ j)) (F₂ (τ j)) (b j) (b j) := by
    apply Units.ext
    have hres : (X.presheaf.map (homOfLE (inter_le_comp (U := coverOpens U) τ (vertex j))).op).hom
        ((X.presheaf.map (homOfLE (inter_le_apply (τ ∘ vertex j) 0)).op).hom (a (τ j)).val) =
        (X.presheaf.map (homOfLE (inter_le_apply τ j)).op).hom (a (τ j)).val := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    change red ((X.presheaf.map (homOfLE (inter_le_comp (U := coverOpens U) τ (vertex j))).op).hom
      ((X.presheaf.map (homOfLE (inter_le_apply (τ ∘ vertex j) 0)).op).hom (a (τ j)).val)) = _
    rw [hres, red_restrict I (τ j) (inter_le_apply τ j)]
    have hv := congrArg (fun v : Γ(quotientReduction f I, r ⁻¹ᵁ coverOpens U (τ j))ˣ =>
      ((quotientReduction f I).presheaf.map (homOfLE (b j)).op).hom v.val) (ha (τ j))
    refine hv.trans ?_
    have hm := LocalFrame.map_transition (F₁ (τ j)) (F₂ (τ j)) le_rfl le_rfl (b j)
    exact congrArg (fun v : Γ(quotientReduction f I, W')ˣ => v.val) hm
  have h₁ := red_pulledTransition I hI eY m₁ hm₁ β₁ hβ₁ τ
  have h₂ := red_pulledTransition I hI eY m₂ hm₂ β₂ hβ₂ τ
  have h₂' : LocalFrame.transition (F₂ (τ 0)) (F₂ (τ 1)) (b 0) (b 1) =
      LocalFrame.transition ((eY (β₂ (τ 0))).pullbackOn m₂ (hβ₂ (τ 0)))
        ((eY (β₂ (τ 1))).pullbackOn m₂ (hβ₂ (τ 1))) (b 0) (b 1) :=
    LocalFrame.transition_mapIso (M := (LineBundle.pullback m₁).obj LY)
      ((eY (β₂ (τ 0))).pullbackOn m₂ (hβ₂ (τ 0))) ((eY (β₂ (τ 1))).pullbackOn m₂ (hβ₂ (τ 1)))
      α.symm (b 0) (b 1)
  have hunit : Units.map red.toMonoidHom
      ((localPullbacksOfReduction f I hI m₂ hm₂ β₂ hβ₂).pulledTransition eY τ 0 0 1) =
      Units.map red.toMonoidHom (LocalPullbacks.twistedTransition
        (localPullbacksOfReduction f I hI m₁ hm₁ β₁ hβ₁) eY w τ 0 0 1) := by
    rw [LocalPullbacks.twistedTransition, map_mul, map_mul, map_inv, hc 0, hc 1, h₁, h₂, ← h₂',
      LocalFrame.transition_inv, LocalFrame.transition_mul, LocalFrame.transition_mul]
  have hval := congrArg (fun v : Γ(quotientReduction f I, W')ˣ => v.val) hunit
  change red ((localPullbacksOfReduction f I hI m₂ hm₂ β₂ hβ₂).pulledTransition eY τ 0 0 1).val =
    red (LocalPullbacks.twistedTransition (localPullbacksOfReduction f I hI m₁ hm₁ β₁ hβ₁)
      eY w τ 0 0 1).val at hval
  have hzero : red (((localPullbacksOfReduction f I hI m₂ hm₂ β₂ hβ₂).pulledTransition eY τ 0 0 1).val -
      (LocalPullbacks.twistedTransition (localPullbacksOfReduction f I hI m₁ hm₁ β₁ hβ₁)
        eY w τ 0 0 1).val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hval
  have hk := (quotientReductionMap_appLE f I W (isAffineOpen_inter f U τ)).2
  exact hk ▸ RingHom.mem_ker.mpr hzero

include hI α in
/-- Corrected pullbacks along two reduced morphisms whose pullbacks of a line bundle
are isomorphic on the reduction agree on the class of its first Chern cocycle. -/
theorem degreeTwoQuotientPullback_firstChern_eq_of_pullbackIso :
    (localPullbacksOfReduction f I hI m₁ hm₁ β₁ hβ₁).degreeTwoQuotientPullback hI
        ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) =
      (localPullbacksOfReduction f I hI m₂ hm₂ β₂ hβ₂).degreeTwoQuotientPullback hI
        ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) := by
  obtain ⟨w, hw⟩ := exists_congruentPullbackPair_of_pullbackIso I hI m₁ m₂ hm₁ hm₂ β₁ β₂ hβ₁ hβ₂
    α eY
  exact LocalPullbacks.degreeTwoQuotientPullback_firstChern_eq_of_congruentPair _ _ eY w hI hw

end Langlands.AlgebraicGeometry.AffineCechDeRham
