import Langlands.Endoscopy.Rigid.Global.Band
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Compatible lattice resolutions of the global rigid characters

A permutation lattice construction of the character sequences in Kaletha,
*Global rigid inner forms*, Lemma 3.5.1. It works over the entire index set.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Resolution

open Galois Finsupp

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

/-- Permutation lattice on the underlying set of the finite character module. -/
abbrev Y := M ι i →₀ ℤ

/-- The generator indexed by a character maps to that character. -/
def present : Y ι i →ₗ[ℤ] M ι i := linearCombination ℤ id

/-- The lattice of relations. -/
abbrev X := LinearMap.ker (present ι i)

theorem present_single (φ : M ι i) (n : ℤ) :
    present ι i (single φ n) = n • φ := linearCombination_single ℤ n φ

theorem present_surjective : Function.Surjective (present ι i) :=
  fun φ => ⟨single φ 1, by rw [present_single, one_smul]⟩

theorem finite_Y : Module.Finite ℤ (Y ι i) := inferInstance
theorem free_Y : Module.Free ℤ (Y ι i) := inferInstance
theorem finite_X : Module.Finite ℤ (X ι i) := inferInstance
theorem free_X : Module.Free ℤ (X ι i) := inferInstance

/-- Galois action on the generators. -/
def actY : Gal(AlgebraicClosure F/F) →* Module.End ℤ (Y ι i) where
  toFun σ := lmapDomain ℤ ℤ (σ • ·)
  map_one' := by
    apply lhom_ext
    intro φ n
    change mapDomain ((1 : Gal(AlgebraicClosure F/F)) • ·) (single φ n) = single φ n
    rw [mapDomain_single, one_smul]
  map_mul' σ τ := by
    apply lhom_ext
    intro φ n
    change mapDomain ((σ * τ) • ·) (single φ n) =
      mapDomain (σ • ·) (mapDomain (τ • ·) (single φ n))
    rw [mapDomain_single, mapDomain_single, mapDomain_single, mul_smul]

theorem present_actY (σ : Gal(AlgebraicClosure F/F)) (y : Y ι i) :
    present ι i (actY ι i σ y) = σ • present ι i y := by
  induction y using induction_linear with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]
  | single φ n =>
    change present ι i (mapDomain (σ • ·) (single φ n)) = _
    rw [mapDomain_single, present_single, present_single, smul_comm]

/-- Induced Galois action on the relations. -/
def actX : Gal(AlgebraicClosure F/F) →* Module.End ℤ (X ι i) where
  toFun σ := (actY ι i σ).restrict fun y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [present_actY, hy, smul_zero]
  map_one' := LinearMap.ext fun x => Subtype.ext <| by
    change actY ι i 1 x.val = x.val
    rw [map_one, Module.End.one_apply]
  map_mul' σ τ := LinearMap.ext fun x => Subtype.ext <| by
    change actY ι i (σ * τ) x.val = actY ι i σ (actY ι i τ x.val)
    rw [map_mul, Module.End.mul_apply]

theorem actX_val (σ : Gal(AlgebraicClosure F/F)) (x : X ι i) :
    (actX ι i σ x).val = actY ι i σ x.val := rfl

theorem actY_of_mem {σ : Gal(AlgebraicClosure F/F)} (h : σ ∈ i.level.subgroup) :
    actY ι i σ = 1 := by
  apply lhom_ext
  intro φ n
  change mapDomain (σ • ·) (single φ n) = single φ n
  rw [mapDomain_single]
  suffices σ • φ = φ by rw [this]
  ext v θ
  rw [M.smul_val]
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
  change φ.val v ((σ⁻¹ : i.level.Quot) * (τ : i.level.Quot)) = _
  rw [inv_eq_one.mpr ((QuotientGroup.eq_one_iff σ).mpr h), one_mul]

theorem actX_of_mem {σ : Gal(AlgebraicClosure F/F)} (h : σ ∈ i.level.subgroup) :
    actX ι i σ = 1 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((actX_val ι i σ x).trans <| by rw [actY_of_mem ι i h]; rfl)

variable {i} {j k : Index F}

/-- Inflation of generators. -/
def incY (h : i ≤ j) : Y ι i →ₗ[ℤ] Y ι j := lmapDomain ℤ ℤ (inflate ι h)

theorem present_incY (h : i ≤ j) (y : Y ι i) :
    present ι j (incY ι h y) = inflate ι h (present ι i y) := by
  induction y using induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | single φ n =>
    change present ι j (mapDomain (inflate ι h) (single φ n)) = _
    rw [mapDomain_single, present_single, present_single, map_zsmul]

/-- Inflation of relations. -/
def incX (h : i ≤ j) : X ι i →ₗ[ℤ] X ι j :=
  (incY ι h).restrict fun y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [present_incY, hy, map_zero]

theorem incX_val (h : i ≤ j) (x : X ι i) : (incX ι h x).val = incY ι h x.val := rfl

theorem incY_actY (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F)) (y : Y ι i) :
    incY ι h (actY ι i σ y) = actY ι j σ (incY ι h y) := by
  change mapDomain (inflate ι h) (mapDomain (σ • ·) y) =
    mapDomain (σ • ·) (mapDomain (inflate ι h) y)
  rw [← mapDomain_comp, ← mapDomain_comp]
  exact congrArg (fun f => mapDomain f y) (funext (inflate_smul h σ))

theorem incX_actX (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F)) (x : X ι i) :
    incX ι h (actX ι i σ x) = actX ι j σ (incX ι h x) :=
  Subtype.ext (incY_actY ι h σ x.val)

theorem incY_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (y : Y ι i) :
    incY ι h' (incY ι h y) = incY ι h'' y := by
  change mapDomain (inflate ι h') (mapDomain (inflate ι h) y) = mapDomain (inflate ι h'') y
  rw [← mapDomain_comp]
  exact congrArg (fun f => mapDomain f y) (funext (inflate_trans h h' h''))

theorem incX_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (x : X ι i) :
    incX ι h' (incX ι h x) = incX ι h'' x := Subtype.ext (incY_trans ι h h' h'' x.val)

/-- Restrict a coefficient vector to the old generators. -/
def resY (h : i ≤ j) : Y ι j →ₗ[ℤ] Y ι i :=
  lcomapDomain (inflate ι h) (inflate_injective h)

theorem resY_incY (h : i ≤ j) (y : Y ι i) : resY ι h (incY ι h y) = y :=
  leftInverse_lcomapDomain_mapDomain (R := ℤ) (inflate ι h) (inflate_injective h) y

theorem incY_injective (h : i ≤ j) : Function.Injective (incY ι h) :=
  Function.LeftInverse.injective (resY_incY ι h)

theorem incX_injective (h : i ≤ j) : Function.Injective (incX ι h) :=
  fun _ _ e => Subtype.ext (incY_injective ι h (congrArg Subtype.val e))

theorem incY_self (h : i ≤ i) (y : Y ι i) : incY ι h y = y :=
  incY_injective ι h (incY_trans ι h h h y)

theorem incX_self (h : i ≤ i) (x : X ι i) : incX ι h x = x :=
  Subtype.ext (incY_self ι h x.val)

/-- Project onto the span of the new generators. -/
def newPart (h : i ≤ j) : Y ι j →ₗ[ℤ] Y ι j :=
  LinearMap.id - (incY ι h).comp (resY ι h)

theorem range_incY (h : i ≤ j) : LinearMap.range (incY ι h) = LinearMap.ker (newPart ι h) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  change _ ↔ y - incY ι h (resY ι h y) = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨z, rfl⟩
    rw [resY_incY]
  · intro e
    exact ⟨_, e.symm⟩

theorem range_incX (h : i ≤ j) :
    LinearMap.range (incX ι h) = LinearMap.ker ((newPart ι h).comp (X ι j).subtype) := by
  ext x
  change x ∈ LinearMap.range (incX ι h) ↔ x.val ∈ LinearMap.ker (newPart ι h)
  rw [← range_incY, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩
  · rintro ⟨y, hy⟩
    have hmem : y ∈ X ι i := by
      apply LinearMap.mem_ker.mpr
      apply inflate_injective (ι := ι) h
      rw [← present_incY, hy, map_zero]
      exact x.property
    exact ⟨⟨y, hmem⟩, Subtype.ext hy⟩

theorem free_coker_incY (h : i ≤ j) : Module.Free ℤ (Y ι j ⧸ LinearMap.range (incY ι h)) := by
  rw [range_incY]
  exact Module.Free.of_equiv (newPart ι h).quotKerEquivRange.symm

theorem free_coker_incX (h : i ≤ j) : Module.Free ℤ (X ι j ⧸ LinearMap.range (incX ι h)) := by
  rw [range_incX]
  exact Module.Free.of_equiv ((newPart ι h).comp (X ι j).subtype).quotKerEquivRange.symm

end Langlands.Endoscopy.Rigid.Global.Resolution
