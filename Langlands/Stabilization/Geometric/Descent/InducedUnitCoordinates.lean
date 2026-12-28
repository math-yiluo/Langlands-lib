import Langlands.Stabilization.Geometric.Descent.InducedClassNumberProof
import Langlands.Stabilization.Geometric.Descent.StableBoundedLift
import Langlands.Global.Arithmetic.SUnitIndex

/-! # S-unit coordinates of bounded points in a product of induced tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical NumberField Valued WithZero TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.InducedClassNumber

open GroupScheme Global Global.AdelicFunctoriality Global.Arithmetic.SUnitIndex
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Langlands.TraceFormula
open scoped FiniteExtension

variable {F : Type u} [Field F] [NumberField F]

/-- A continuous multiplicative coordinate on a compact group has trivial valuation. -/
theorem valuation_on_compact {A : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    {L : Type u} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (f : A →* w.adicCompletion L) (hf : Continuous f) (a : A) : Valued.v (f a) = 1 := by
  let t (x : A) : ℤᵐ⁰ := Valued.v (f x)
  have hp (x : A) : 0 < t x := by
    apply lt_of_le_of_ne zero_le
    intro h
    have he : t x * t x⁻¹ = 1 := by
      rw [show t x * t x⁻¹ = t (x * x⁻¹) by simp only [t, map_mul], mul_inv_cancel]
      simp [t]
    rw [← h, zero_mul] at he
    exact zero_ne_one he
  have hc : IsLocallyConstant t := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    exact (hf.tendsto x) (Valued.locally_const (hp x).ne')
  have ht := hc.range_finite
  obtain ⟨b, hb, hmax⟩ := ht.toFinset.exists_max_image id
    ⟨_, ht.mem_toFinset.mpr (Set.mem_range_self (f := t) 1)⟩
  obtain ⟨y, rfl⟩ := ht.mem_toFinset.mp hb
  have hle (x : A) : t x ≤ 1 := by
    apply (mul_le_iff_le_one_right (hp y)).mp
    have he : t y * t x = t (y * x) := by simp only [t, map_mul]
    rw [he]
    exact hmax _ (ht.mem_toFinset.mpr (Set.mem_range_self _))
  apply le_antisymm (hle a)
  have hmul : t a⁻¹ * t a = 1 := by
    rw [show t a⁻¹ * t a = t (a⁻¹ * a) by simp only [t, map_mul], inv_mul_cancel]
    simp [t]
  exact hmul.symm.le.trans (mul_le_of_le_one_left zero_le (hle _))

/-- The finite places of `L` above the finite places in `S`. -/
def aboveSet (L : Type u) [Field L] [NumberField L] [Algebra F L] (S : Finset (Place F)) :
    Finset (HeightOneSpectrum (𝓞 L)) :=
  (S.preimage Sum.inr Sum.inr_injective.injOn).biUnion fun v =>
    Finset.univ.image fun q : FinitePlacesAbove L v => q.val

theorem mem_aboveSet {L : Type u} [Field L] [NumberField L] [Algebra F L] {S : Finset (Place F)}
    (w : HeightOneSpectrum (𝓞 L)) (hw : Sum.inr (w.under (𝓞 F)) ∈ S) :
    w ∈ aboveSet L S := by
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_preimage.mpr hw,
    Finset.mem_image.mpr ⟨⟨w, liesOver_under w⟩, Finset.mem_univ _, rfl⟩⟩

variable {n : ℕ} (E : Fin n → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra F (E i)] [∀ i, FiniteDimensional F (E i)]

/-- Project a local model point to a coordinate of the product of completed fields. -/
def completedCoordinate (v : Global.FinitePlace F) (i : Fin n) (w : FinitePlacesAbove (E i) v) :
    FinitePlaceGroupPoints F (Model E) v →* w.1.adicCompletion (E i) :=
  (Units.coeHom _).comp ((placeCoordinate (E i) v w).comp
    ((component E v i).comp (chart E v).toMonoidHom))

theorem continuous_completedCoordinate (v : Global.FinitePlace F) (i : Fin n)
    (w : FinitePlacesAbove (E i) v) : Continuous (completedCoordinate E v i w) := by
  let : Algebra (v.adicCompletion F) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
    LocalBaseChangeAlgebra.algebra F (E i) (.inr v)
  have : IsModuleTopology (v.adicCompletion F) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
    LocalBaseChangeAlgebra.isModuleTopology F (E i) (.inr v)
  let f : LocalBaseChangeAlgebra F (E i) (.inr v) →ₗ[v.adicCompletion F]
      (∀ q : FinitePlacesAbove (E i) v, q.1.adicCompletion (E i)) :=
    (finiteTensorMap (L := E i) v).toLinearMap
  have h : Continuous f := IsModuleTopology.continuous_of_linearMap f
  exact (continuous_apply w).comp (h.comp ((continuous_apply i).comp
    (Units.continuous_val.comp (chart E v).continuous)))

theorem rationalPoint_mem_sUnits {S : Finset (Place F)} {a : (∀ i, E i)ˣ}
    (ha : BoundedOutside S (rationalPoint (F := F) E a)) (i : Fin n) :
    Units.map (Pi.evalMonoidHom E i) a ∈ sUnits (E i) (aboveSet (E i) S) := by
  intro w hw
  let v := w.under (𝓞 F)
  let q : FinitePlacesAbove (E i) v := ⟨w, liesOver_under w⟩
  obtain ⟨U, hU, hmem⟩ := ha (.inr v) (fun hv => hw (mem_aboveSet w hv))
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hv := valuation_on_compact w ((completedCoordinate E v i q).comp U.subtype)
    ((continuous_completedCoordinate E v i q).comp continuous_subtype_val) ⟨_, hmem⟩
  have he : completedCoordinate E v i q (localSection (rationalPoint (F := F) E a) (.inr v)) =
      algebraMap (E i) (w.adicCompletion (E i)) ((a : ∀ i, E i) i) := by
    change finiteTensorMap (L := E i) v ((chart E v
      (localSection (rationalPoint (F := F) E a) (.inr v)) : LocalAlgebra E v) i) q = _
    rw [chart_localSection, val_localUnits_apply, finiteTensorMap_one_tmul]
  change Valued.v (completedCoordinate E v i q (localSection (rationalPoint (F := F) E a) (.inr v))) = 1 at hv
  rw [he] at hv
  exact (valuedAdicCompletion_eq_valuation' w ((a : ∀ i, E i) i)).symm.trans hv

/-- A group embedded in the model with bounded image is finitely generated. -/
theorem fg_of_bounded {A : Type*} [CommGroup A] (S : Finset (Place F))
    (f : A →* rationalPoints (Model (F := F) E)) (hi : Function.Injective f)
    (hb : ∀ a, BoundedOutside S (f a)) : Group.FG A := by
  let e := FiniteAlgebraUnits.rationalPointsEquiv (modelBasis (F := F) E)
  let U (i : Fin n) := sUnits (E i) (aboveSet (E i) S)
  have hm (a : A) : BoundedOutside S (rationalPoint (F := F) E (e (f a))) := by
    change BoundedOutside S (e.symm (e (f a)))
    rw [e.symm_apply_apply]
    exact hb a
  let p (i : Fin n) : A →* U i :=
    ((Units.map (Pi.evalMonoidHom E i)).comp (e.toMonoidHom.comp f)).codRestrict (U i)
      (fun a => rationalPoint_mem_sUnits E (hm a) i)
  let l : Additive A →ₗ[ℤ] (∀ i, Additive (U i)) :=
    LinearMap.pi fun i => (MonoidHom.toAdditive (p i)).toIntLinearMap
  have hl : Function.Injective l := by
    intro a b h
    apply Additive.toMul.injective
    apply hi
    apply e.injective
    apply Units.ext
    funext i
    exact congrArg (fun z : Additive (U i) => ((z.toMul.val : (E i)ˣ) : E i)) (congrFun h i)
  have : ∀ i, Module.Finite ℤ (Additive (U i)) := fun i =>
    inferInstanceAs (Module.Finite ℤ (Additive (sUnits (E i) (aboveSet (E i) S))))
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective l hl))

end Langlands.Stabilization.Geometric.Descent.InducedClassNumber
