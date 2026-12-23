import Langlands.Endoscopy.Weighted.DiagonalJetSections

/-! # Prescribing coefficients on a single orbit of branches -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates Langlands.Galois.FiniteField

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool} {N : ℕ}

local notation "G" => Gal(K/k) × rootsOfUnity n K

namespace FibrePoint
variable (o : P.FibrePoint s)

/-- Combined action of coefficient automorphisms and deck transformations. -/
def move (g : Gal(K/k) × rootsOfUnity n K) : P.FibrePoint s :=
  (o.conjugate g.1).translate g.2

@[simp] theorem move_one : o.move 1 = o := by simp [move]

theorem move_mul (g h : G) : o.move (g * h) = (o.move h).move g := by
  simp only [move, Prod.fst_mul, Prod.snd_mul, conjugate_translate, conjugate_mul]
  rw [mul_comm, translate_mul]

/-- Orbit of a split point under the two commuting actions. -/
def orbit : Set (P.FibrePoint s) := Set.range o.move

@[simp] theorem mem_orbit : o ∈ o.orbit := ⟨1, o.move_one⟩

@[simp] theorem move_mem_orbit (r : P.FibrePoint s) (g : G) :
    r.move g ∈ o.orbit ↔ r ∈ o.orbit := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨g⁻¹ * h, by rw [move_mul, he, ← move_mul, inv_mul_cancel, move_one]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨g * h, o.move_mul g h⟩

end FibrePoint

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k D)
  (δ : rootsOfUnity n K →* D.Aut)

local notation "I" => Fin (Module.finrank ℤ U)

/-- Transformation of a single coefficient vector. -/
def carry (g : Gal(K/k) × rootsOfUnity n K) (v : Fin (Module.finrank ℤ U) → K)
    (i : Fin (Module.finrank ℤ U)) : K :=
  ∑ l, matrix T δ g.2 i l • g.1 (v l)

omit [Finite k] [Finite K] in
@[simp] theorem carry_one (v : I → K) : carry T δ 1 v = v := by
  funext i
  simp [carry, matrix_one, Matrix.one_apply, ite_smul]

omit [Finite k] [Finite K] in
@[simp] theorem carry_galois (σ : Gal(K/k)) (v : I → K) (i : I) :
    carry T δ (σ, 1) v i = σ (v i) := by
  simp [carry, matrix_one, Matrix.one_apply, ite_smul]

omit [Finite k] [Finite K] in
@[simp] theorem carry_deck (ξ : rootsOfUnity n K) (v : I → K) (i : I) :
    carry T δ (1, ξ) v i = ∑ l, matrix T δ ξ i l • v l := by simp [carry]

variable {T δ}

omit [Finite k] [Finite K] in
theorem carry_mul (h : LinearAction T δ) (g b : G) (v : I → K) :
    carry T δ (g * b) v = carry T δ g (carry T δ b v) := by
  funext i
  simp only [carry, Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, map_sum, map_smul]
  rw [mul_comm g.2 b.2, h.matrix_mul]
  simp_rw [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]

/-- The stabilizer of the point must fix each proposed coefficient vector. -/
def Fits (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut)
    (o : P.FibrePoint s) (v : Fin N → Fin (Module.finrank ℤ U) → K) : Prop :=
  ∀ g : Gal(K/k) × rootsOfUnity n K, o.move g = o → ∀ j, carry T δ g (v j) = v j

variable {o : P.FibrePoint s} {v : Fin N → Fin (Module.finrank ℤ U) → K}
  {y : Fin (Module.finrank ℤ U) → P.Jets s N}

theorem Fits.congr (hv : Fits T δ o v) (h : LinearAction T δ)
    {g b : G} (he : o.move g = o.move b) (j : Fin N) :
    carry T δ g (v j) = carry T δ b (v j) := by
  have he' : o.move (b⁻¹ * g) = o := by
    rw [FibrePoint.move_mul, he, ← FibrePoint.move_mul, inv_mul_cancel, FibrePoint.move_one]
  calc
    _ = carry T δ (b * (b⁻¹ * g)) (v j) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [carry_mul h, hv _ he']

theorem JetData.move (hy : P.JetData s N T δ y) (r : P.FibrePoint s) (g : G) (j : Fin N) :
    (fun i => y i j (r.move g)) = carry T δ g (fun i => y i j r) := by
  funext i
  simp only [FibrePoint.move, hy.equivariant, carry]
  exact Finset.sum_congr rfl fun l _ => by rw [(hy.rational l j).galois]

theorem JetData.fits (hy : P.JetData s N T δ y) (r : P.FibrePoint s) :
    Fits T δ r (fun j i => y i j r) := by
  intro g hg j
  rw [← hy.move, hg]

theorem jetData_of_move (he : ∀ (r : P.FibrePoint s) (g : G) (j : Fin N),
    (fun i => y i j (r.move g)) = carry T δ g (fun i => y i j r)) :
    P.JetData s N T δ y where
  rational i j r := by
    simpa [FibrePoint.move] using congrFun (he r (arithmetic k K, 1) j) i
  equivariant ξ i j r := by
    simpa [FibrePoint.move] using congrFun (he r (1, ξ) j) i

theorem jetData_zero : P.JetData s N T δ 0 := by
  apply jetData_of_move
  intro r g j
  funext i
  simp [carry]

/-- Change the data on one orbit, leaving all other orbits untouched. -/
theorem Fits.replace (hv : Fits T δ o v) (h : LinearAction T δ) (hy : P.JetData s N T δ y) :
    ∃ z, P.JetData s N T δ z ∧ (∀ i j, z i j o = v j i) ∧
      ∀ r ∉ o.orbit, ∀ i j, z i j r = y i j r := by
  classical
  let w (r : P.FibrePoint s) (j : Fin N) : I → K :=
    if hr : r ∈ o.orbit then carry T δ (Classical.choose hr) (v j) else fun i => y i j r
  have hw (g : G) (j : Fin N) : w (o.move g) j = carry T δ g (v j) := by
    have hr : o.move g ∈ o.orbit := ⟨g, rfl⟩
    simp only [w, dite_eq_left hr]
    exact hv.congr h (Classical.choose_spec hr) j
  have ho (r : P.FibrePoint s) (hr : r ∉ o.orbit) (j : Fin N) :
      w r j = fun i => y i j r := by simp only [w, dite_eq_right hr]
  refine ⟨fun i j r => w r j i, jetData_of_move ?_, ?_, ?_⟩
  · intro r g j
    change w (r.move g) j = carry T δ g (w r j)
    by_cases hr : r ∈ o.orbit
    · obtain ⟨b, rfl⟩ := hr
      rw [← FibrePoint.move_mul, hw, hw, carry_mul h]
    · rw [ho _ (mt (o.move_mem_orbit r g).mp hr), ho _ hr]
      exact hy.move r g j
  · intro i j
    simpa using congrFun (hw 1 j) i
  · exact fun r hr i j => congrFun (ho r hr j) i

end Langlands.Endoscopy.Weighted.DiagonalPencil
