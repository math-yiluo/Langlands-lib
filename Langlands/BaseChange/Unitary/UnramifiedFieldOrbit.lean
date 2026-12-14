import Langlands.LocalField.UnramifiedMap
import Langlands.BaseChange.Unitary.IntegralBlockOrbit

/-! # Integral block orbits from towers of unramified local fields -/

set_option autoImplicit false
noncomputable section

open ValuativeRel
universe u

namespace Langlands.BaseChange.Unitary

open LocalField GeneralLinear

/-- A multiplier field and a single conjugation orbit of its coefficient fields. -/
structure UnramifiedFieldOrbit (K : Type u) [Field K] [TopologicalSpace K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] where
  L : Type u
  [field : Field L]
  [topology : TopologicalSpace L]
  [rel : ValuativeRel L]
  [localField : IsNonarchimedeanLocalField L]
  base : UnramifiedMap K L
  W : Type u
  [index : Fintype W]
  [dec : DecidableEq W]
  E : W → Type u
  [coeff : ∀ w, Field (E w)]
  [coeffTopology : ∀ w, TopologicalSpace (E w)]
  [coeffRel : ∀ w, ValuativeRel (E w)]
  [coeffLocal : ∀ w, IsNonarchimedeanLocalField (E w)]
  scalar : ∀ w, UnramifiedMap L (E w)
  bar : W → W
  c : ∀ w, UnramifiedMap (E (bar w)) (E w)
  commutes : ∀ w x, (c w).hom ((scalar (bar w)).hom x) = (scalar w).hom x
  involutive : ∀ (x : ∀ w, E w) w, (c w).hom ((c (bar w)).hom (x (bar (bar w)))) = x w
  fixed : ∀ x : ∀ w, E w, (∀ w, (c w).hom (x (bar w)) = x w) → ∃ r : L, ∀ w, x w = (scalar w).hom r
  i : W
  orbit : ∀ w, w = i ∨ w = bar i
  moved : ∃ x : ∀ w, E w, x i ≠ (c i).hom (x (bar i))

namespace UnramifiedFieldOrbit

attribute [instance] field topology rel localField index dec coeff coeffTopology coeffRel coeffLocal

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] (D : UnramifiedFieldOrbit K)

abbrev R := ↥𝒪[D.L]
abbrev B (w : D.W) := ↥𝒪[D.E w]

instance baseAlg : Algebra 𝒪[K] D.R := D.base.integerMap.toAlgebra
instance coeffAlg (w : D.W) : Algebra D.R (D.B w) := (D.scalar w).integerMap.toAlgebra
instance groundAlg (w : D.W) : Algebra 𝒪[K] (D.B w) := ((D.scalar w).comp D.base).integerMap.toAlgebra
instance tower (w : D.W) : IsScalarTower 𝒪[K] D.R (D.B w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Restrict conjugation to the coefficient orders. -/
def integerConj (w : D.W) : D.B (D.bar w) →ₐ[D.R] D.B w :=
  { (D.c w).integerMap with commutes' := fun x => Subtype.ext (D.commutes w x) }

theorem integer_fixed (x : ∀ w, D.B w) (h : ∀ w, D.integerConj w (x (D.bar w)) = x w) :
    ∃ r : D.R, ∀ w, x w = algebraMap D.R (D.B w) r := by
  obtain ⟨r,hr⟩ := D.fixed (fun w => (x w : D.E w)) (fun w => congrArg Subtype.val (h w))
  have hi : valuation (D.E D.i) ((D.scalar D.i).hom r) ≤ 1 := by
    rw [← hr]
    exact (x D.i).property
  exact ⟨⟨r,(mem_integers_map_iff_of_continuous _ (D.scalar D.i).continuous r).mp hi⟩,
    fun w => Subtype.ext (hr w)⟩

theorem integer_moved : ∃ x : ∀ w, D.B w, x D.i ≠ D.integerConj D.i (x (D.bar D.i)) := by
  by_cases he : D.bar D.i = D.i
  · obtain ⟨x,hx⟩ := D.moved
    have hl (y : ∀ w, D.E w) (hy : y D.i ∈ 𝒪[D.E D.i])
        (hne : y D.i ≠ (D.c D.i).hom (y (D.bar D.i))) :
        ∃ z : ∀ w, D.B w, z D.i ≠ D.integerConj D.i (z (D.bar D.i)) := by
      classical
      let z : ∀ w, D.B w := fun w => if h : y w ∈ 𝒪[D.E w] then ⟨y w,h⟩ else 0
      have hz (w : D.W) (hw : w = D.i) : (z w : D.E w) = y w := by
        subst w
        simp [z,hy]
      refine ⟨z,fun h => hne ?_⟩
      exact (hz D.i rfl).symm.trans ((congrArg Subtype.val h).trans
        (congrArg (D.c D.i).hom (hz _ he)))
    rcases (valuation (D.E D.i)).valuationSubring.mem_or_inv_mem (x D.i) with hi | hi
    · exact hl x hi hx
    · exact hl (fun w => (x w)⁻¹) hi (by rw [map_inv₀]; exact fun h => hx (inv_injective h))
  · refine ⟨Pi.single D.i 1, ?_⟩
    rw [Pi.single_eq_same, Pi.single_eq_of_ne he, map_zero]
    exact one_ne_zero

/-- Apply the ring of integers construction to an unramified orbit and its block shapes. -/
def integral {n : ℕ} (shape : D.W → BlockShape n)
    (hr : ∀ w, shape (D.bar w) = (shape w).reverse) : IntegralBlockOrbit 𝒪[K] n where
  R := D.R
  finite := D.base.integer_properties.1
  free := D.base.integer_properties.2.1
  etale := D.base.integer_properties.2.2
  W := D.W
  E := D.B
  coeffFinite := fun w => (D.scalar w).integer_properties.1
  coeffFree := fun w => (D.scalar w).integer_properties.2.1
  coeffEtale := fun w => (D.scalar w).integer_properties.2.2
  bar := D.bar
  c := D.integerConj
  involutive := fun x w => Subtype.ext (D.involutive (fun v => (x v : D.E v)) w)
  fixed := D.integer_fixed
  i := D.i
  injective := fun _ _ h => Subtype.ext ((D.scalar D.i).hom.injective (congrArg Subtype.val h))
  moved := D.integer_moved
  shape := shape
  reverse := hr
  length w := by
    rcases D.orbit w with rfl | rfl
    · rfl
    · rw [hr]; rfl

end UnramifiedFieldOrbit
end Langlands.BaseChange.Unitary
