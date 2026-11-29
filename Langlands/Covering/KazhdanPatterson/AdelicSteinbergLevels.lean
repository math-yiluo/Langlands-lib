import Langlands.Covering.KazhdanPatterson.AdelicDiagonal
import Langlands.Covering.KazhdanPatterson.IntegralRootLifts

/-! # Integral levels for the rational adelic Steinberg maps -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Filter
open Matrix (SpecialLinearGroup)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

section Local

variable {F E A : Type u} [Field F] [Field E] [CommGroup A] {r : ℕ} (f : F →+* E)
  (hc : (typeASteinbergProjection r E).ker ≤ Subgroup.center (TypeASteinbergGroup r E))
  (ρ : (typeASteinbergProjection r E).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) E)}
  (s : J →* (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension)
  (hs : ∀ x, (s x).right = x.val)

include hs in
private theorem steinbergFieldPushoutLevelMap_root_coordinates (O : Subring E)
    (hJ : J = integralSpecialLinear (r + 1) O) (e : ℕ) (hA : ∀ a : A, a ^ e = 1)
    (he : (e : E) ≠ 0) (hei : (e : E)⁻¹ ∈ O) (α : TypeARoot (r + 1)) (t : F) (ht : f t ∈ O) :
    let w := SteinbergGroup.rootGenerator (typeASteinbergData r) α t
    let x := steinbergFieldPushoutLevelMap f hc ρ s w
    x.left = 1 ∧ x.right ∈ J := by
  subst J
  dsimp only
  refine ⟨steinbergFieldPushoutLevelMap_root_left f hc ρ O s hs hA he hei α t ht, ?_⟩
  rw [steinbergFieldPushoutLevelMap_right, ← MonoidHom.comp_apply,
    ← typeASteinbergProjection_fieldMap f, MonoidHom.comp_apply, SteinbergGroup.fieldMap_rootGenerator,
    typeASteinbergProjection_rootGenerator]
  exact transvection_mem_integralSpecialLinear O α.property _ ht

end Local

section Adelic

variable {ι : Type v} {F A : Type u} {E : ι → Type u} [Field F] [CommGroup A] [∀ i, Field (E i)] {r : ℕ}
  {J : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (E i))}
  (hc : ∀ i, (typeASteinbergProjection r (E i)).ker ≤ Subgroup.center (TypeASteinbergGroup r (E i)))
  (ρ : ∀ i, (typeASteinbergProjection r (E i)).ker →* A)
  (s : ∀ i, J i →* (steinbergPushoutCocycle (r := r) (F := E i) (A := A) (hc i) (ρ i)).Extension)
  (hs : ∀ i (x : J i), (s i x).right = x.val)

/-- The special-linear adelic input obtained by normalizing each Steinberg pushout on its level. -/
noncomputable def steinbergAdelicLevelData : RestrictedProductCocycleData J A :=
  RestrictedProductCocycleData.ofLevelSplittings
    (fun i => steinbergPushoutCocycle (r := r) (F := E i) (A := A) (hc i) (ρ i)) s hs

variable (O : ∀ i, Subring (E i)) (diagonal : F →+* (Πʳ i, [E i, O i]))

/-- Local maps from the rational Steinberg group in the selected level coordinates. -/
noncomputable def steinbergAdelicLevelMaps (i : ι) :
    TypeASteinbergGroup r F →* ((steinbergAdelicLevelData hc ρ s hs).localCocycle i).Extension :=
  steinbergFieldPushoutLevelMap (adeleDiagonalAt O diagonal i) (hc i) (ρ i) (s i)

variable (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1)
  (hJ : ∀ᶠ i in cofinite, J i = integralSpecialLinear (r + 1) (O i))

include he hA hJ in
/-- The root generators lift into the local levels away from finitely many places. -/
theorem steinbergAdelicLevelMaps_eventually_root_mem (α : TypeARoot (r + 1)) (t : F) :
    ∀ᶠ i in cofinite, steinbergAdelicLevelMaps hc ρ s hs O diagonal i
        (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) ∈
      (steinbergAdelicLevelData hc ρ s hs).liftedLevel i := by
  filter_upwards [hJ, eventually_inv_degree_mem O diagonal e, (diagonal t).eventually] with i hji hei ht
  apply ((steinbergAdelicLevelData hc ρ s hs).mem_liftedLevel_iff i _).mpr
  let f := adeleDiagonalAt O diagonal i
  have he' : (e : E i) ≠ 0 := by
    simpa only [map_natCast, map_zero] using f.injective.ne he
  exact steinbergFieldPushoutLevelMap_root_coordinates f (hc i) (ρ i) (s i) (hs i)
    (O i) hji e hA he' hei α t ht

variable (H : ∀ i, (E i)ˣ →* (E i)ˣ →* A)
  (hcoeff : ∀ i (α : TypeARoot (r + 1)) (a b : (E i)ˣ),
    ρ i (typeASteinbergDefect α a b) = (H i a b)⁻¹)
  (hrec : ∀ a b : Fˣ, (∏ᶠ i, H i (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom a)
    (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom b)) = 1)

include hcoeff hrec in
private theorem steinbergAdelicLevelMaps_defect_reciprocity (α : TypeARoot (r + 1)) (a b : Fˣ) :
    (∏ᶠ i, (steinbergAdelicLevelMaps hc ρ s hs O diagonal i (typeASteinbergDefect α a b).val).left) = 1 := by
  let symbol (i : ι) := H i (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom a)
    (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom b)
  have hx (i : ι) :
      (steinbergAdelicLevelMaps hc ρ s hs O diagonal i (typeASteinbergDefect α a b).val).left =
        (symbol i)⁻¹ := by
    change (steinbergFieldPushoutLevelMap (adeleDiagonalAt O diagonal i) (hc i) (ρ i) (s i)
      (typeASteinbergDefect α a b).val).left = _
    rw [steinbergFieldPushoutLevelMap_kernel_left, typeASteinbergKernelMap_torusDefect, hcoeff]
  rw [show (fun i => (steinbergAdelicLevelMaps hc ρ s hs O diagonal i
    (typeASteinbergDefect α a b).val).left) = fun i => (symbol i)⁻¹ from funext hx]
  rw [finprod_inv_distrib, hrec, inv_one]

variable (hTor : Function.Injective (typeATorusQuotientProjection r F))

/-- Rational splitting of the level-normalized special-linear cover from local Steinberg
pushouts and the Hilbert product formula. -/
noncomputable def steinbergAdelicIntegralRationalLift : SpecialLinearGroup (Fin (r + 1)) F →*
    (steinbergAdelicLevelData hc ρ s hs).cocycle.Extension :=
  steinbergAdelicRationalLift (steinbergAdelicLevelData hc ρ s hs)
    (steinbergAdelicLevelMaps hc ρ s hs O diagonal)
    (steinbergAdelicLevelMaps_eventually_root_mem hc ρ s hs O diagonal e he hA hJ)
    (adeleDiagonalAt O diagonal) (fun i => steinbergFieldPushoutLevelMap_right _ _ _ (s i)) hTor
    (steinbergAdelicLevelMaps_defect_reciprocity hc ρ s hs O diagonal H hcoeff hrec)

@[simp]
theorem steinbergAdelicIntegralRationalLift_right_apply (x : SpecialLinearGroup (Fin (r + 1)) F) (i : ι) :
    (steinbergAdelicIntegralRationalLift hc ρ s hs O diagonal e he hA hJ H hcoeff hrec hTor x).right i =
      SpecialLinearGroup.map (adeleDiagonalAt O diagonal i) x :=
  steinbergAdelicRationalLift_right_apply _ _ _ _ _ _ _ x i

end Adelic

end Langlands.KazhdanPatterson
