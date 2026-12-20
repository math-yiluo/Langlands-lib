import Langlands.Endoscopy.Weighted.KostantAOne
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Quadratic descent to the companion tangent -/

noncomputable section

universe u

open AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Nonstandard.AOne
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.KostantAOne

open AOnePair (point)

section Orbit

variable {k : Type*} [Field k]

private theorem point_one (x : k) : point x (1 : ℤ) = x :=
  (LinearMap.ringLmapEquivSelf ℤ ℤ k).apply_symm_apply x

private theorem point_neg_one (x : k) : point x (-1 : ℤ) = -x := by
  change (-1 : ℤ) • x = -x
  simp

private theorem coord_ext {X Y : ToralPoint based k} (h : X (1 : ℤ) = Y (1 : ℤ)) : X = Y :=
  (LinearMap.ringLmapEquivSelf ℤ ℤ k).injective h

private theorem sign (w : ℤ ≃ₗ[ℤ] ℤ) : w.symm 1 = 1 ∨ w.symm 1 = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := w 1)
  change w.symm 1 • w 1 = (1 : ℤ)
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]

/-- The square of the weight coordinate separates the rank-one Weyl orbits. -/
theorem orbit_iff (X : ToralPoint based k) (x : k) :
    toralOrbit Set.univ X = toralOrbit Set.univ (point x) ↔ X (1 : ℤ) ^ 2 = x ^ 2 := by
  rw [eq_comm, toralOrbit_eq_iff, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨w, _, rfl⟩
    change point x (w.symm (1 : ℤ)) = x ∨ point x (w.symm (1 : ℤ)) = -x
    rcases sign w with h | h
    · exact .inl ((congrArg (fun a : ℤ => point x a) h).trans (point_one x))
    · exact .inr ((congrArg (fun a : ℤ => point x a) h).trans (point_neg_one x))
  · rintro (h | h)
    · exact ⟨1, Subgroup.one_mem _, coord_ext ((point_one x).trans h.symm)⟩
    · refine ⟨based.datum.reflection true,
        Subgroup.subset_closure ⟨true, Set.mem_univ _, rfl⟩, coord_ext ?_⟩
      have hn : (based.datum.reflection true).symm (1 : ℤ) = (-1 : ℤ) := by
        change (datum.reflection true).symm 1 = -1
        decide
      change point x ((based.datum.reflection true).symm (1 : ℤ)) = _
      rw [hn, point_neg_one, h]

private theorem regular [NeZero (2 : k)] {x : k} (hx : x ≠ 0) : ToralRegular (point x) := by
  intro i
  change Bool at i
  change (datum.root i : ℤ) • x ≠ 0
  change ((if (i : Bool) then 2 else -2) : ℤ) • x ≠ 0
  split <;> simp [zsmul_eq_mul, hx, two_ne_zero]

end Orbit

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "d" => algebraMap F K (LocalField.uniformizer F)

private theorem uniformizer_nonsquare (a : F) : a ^ 2 ≠ LocalField.uniformizer F := by
  intro ha
  have h := congrArg (FML.ord F) ha
  rw [sq, FML.ord_mul, LocalField.ord_uniformizer] at h
  generalize FML.ord F a = v at h
  cases v with
  | top => simp at h
  | coe n =>
    have he : n + n = 1 := WithTop.coe_injective (by simpa using h)
    omega

private theorem root_ne_zero {x : K} (hx : x ^ 2 = d) : x ≠ 0 := by
  rintro rfl
  exact ((map_ne_zero (algebraMap F K)).mpr (LocalField.uniformizer_ne_zero F))
    (by simpa using hx.symm)

private theorem root_conjugation {x : K} (hx : x ^ 2 = d) :
    ∃ σ : Gal(K/F), σ x = -x ∧ σ x ≠ x := by
  have hm : ¬ ∀ σ : Gal(K/F), σ x = x := by
    intro h
    obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
    apply uniformizer_nonsquare F a
    apply (algebraMap F K).injective
    rw [map_pow, hx]
  obtain ⟨σ, hs⟩ := not_forall.mp hm
  have he : σ x ^ 2 = x ^ 2 := by rw [← map_pow, hx, σ.commutes]
  exact ⟨σ, (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hs, hs⟩

private theorem integral_coordinates {x : K} (hx : x ^ 2 = d) (i : ℤ) :
    0 ≤ LocalField.algebraicExtensionAddValuation F K (point x i) := by
  let v := LocalField.algebraicExtensionAddValuation F K
  have hbase : v d = 1 := by
    simpa using LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K
      (n := 1) (LocalField.ord_uniformizer F)
  have hv : 0 ≤ v x := by
    rw [← hx, sq, v.map_mul] at hbase
    by_contra! h
    have hle : v x + v x ≤ 0 := add_nonpos h.le h.le
    rw [hbase] at hle
    exact not_le.mpr zero_lt_one hle
  let A : AddSubgroup K := {
    carrier := {z | 0 ≤ v z}
    add_mem' := fun ha hb => (le_min ha hb).trans (v.map_add _ _)
    zero_mem' := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
    neg_mem' := fun {z} h => le_trans h (v.map_neg z).symm.le }
  exact A.zsmul_mem hv i

private theorem quadratic_parameter [NeZero (2 : K)] {x : K} (hx : x ^ 2 = d) :
    ∃ b : Parameter F, QuadraticOrbit F b := by
  have test (X : ToralPoint based K) :
      toralOrbit Set.univ X = toralOrbit Set.univ (point x) ↔ X (1 : ℤ) ^ 2 = d := by
    rw [orbit_iff, hx]
  let b : Parameter F := ⟨toralOrbit Set.univ (point x),
    ⟨point x, rfl, regular (root_ne_zero F hx)⟩, by
      intro σ X hX
      apply (test _).mpr
      have h1 : (1 : based.datum.Aut).weightEquiv = 1 := by ext; rfl
      rw [MonoidHom.one_apply, h1]
      change (σ (X (1 : ℤ))) ^ 2 = d
      rw [← map_pow, (test _).mp hX, σ.commutes]⟩
  obtain ⟨σ, hs, hn⟩ := root_conjugation F hx
  refine ⟨b, ⟨point x, rfl, integral_coordinates F hx⟩, test, σ, ?_⟩
  intro X hX
  have he := (orbit_iff X x).mp hX
  have hboth : σ (X (1 : ℤ)) = -X (1 : ℤ) ∧ σ (X (1 : ℤ)) ≠ X (1 : ℤ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h]; exact ⟨hs, hn⟩
    · rw [h, map_neg]; exact ⟨congrArg Neg.neg hs, mt neg_inj.mp hn⟩
  exact ⟨coord_ext hboth.1, fun h => hboth.2 (congrArg (fun Y : ToralPoint based K =>
    Y (1 : ℤ)) h)⟩

end Local

section Matrices

variable {k : Type*} [Field k]

private theorem companion_trace (a : k) : (companion a).trace = 0 := by
  simp [companion, Matrix.trace, Fin.sum_univ_two]

private theorem cartan_trace (x : k) : (cartan x).trace = 0 := by
  simp [cartan, Matrix.trace, Fin.sum_univ_two]

private theorem lift_det (x : k) : (lift x).det = 1 := by
  rw [lift, Matrix.det_mul]
  simp [Matrix.det_fin_two]

variable [NeZero (2 : k)]

/-- Determinant cuts out one matrix in the principal slice. -/
theorem slice_iff (x : k) (Z : Matrix (Fin 2) (Fin 2) k) :
    InSlice Z ∧ Z.det = (cartan x).det ↔ Z = companion (x ^ 2) := by
  constructor
  · rintro ⟨⟨ht, hc⟩, hd⟩
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hc.eq
    have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) hc.eq
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
    simp [Matrix.trace, Fin.sum_univ_two, h₂, ← two_mul, two_ne_zero] at ht
    have h₀ : Z 1 0 = 1 := sub_eq_zero.mp h₁
    simp [Matrix.det_fin_two, cartan, h₀, ht, ← sq] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [companion, h₀, h₂, ht, hd]
  · rintro rfl
    refine ⟨⟨companion_trace _, ?_⟩, ?_⟩
    · show _ * _ = _ * _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [companion, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [companion, cartan, Matrix.det_fin_two, sq]

private theorem intertwine {x : k} (hx : x ≠ 0) :
    lift x * cartan x = companion (x ^ 2) * lift x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift, cartan, companion, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem sign_transition {x : k} (hx : x ≠ 0) {F : Type*} [Field F] [Algebra F k]
    (σ : k ≃ₐ[F] k) (hs : σ x = -x) : (lift x).map σ = lift x * correction x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift, correction, Matrix.mul_apply, Fin.sum_univ_two, hs, map_ofNat] <;>
    (try field_simp) <;> ring

end Matrices

section Descent

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "d" => algebraMap F K (LocalField.uniformizer F)
local notation "e" => SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of F K)

private theorem extend_matrix (y : RationalLie.Space (group F)) :
    SpecialLinear.lieMatrix (GeometricLie.extend K (group F) y).val =
      (SpecialLinear.lieMatrix y).map (Algebra.ofId F K) := by
  let ρ : MatrixRepresentation (group F) (Fin 2) :=
    SpecialLinear.inclusion (Fin 2) (CommRingCat.of F)
  exact ρ.tangentMatrix_naturality (Algebra.ofId F K) y.toMul

private theorem adjoint_matrix (g : GeometricLie.Points K (group F))
    (H : Additive (lieKernel (group F) K)) :
    SpecialLinear.lieMatrix (adjoint (group F) K g H) =
      ((e) g).val * SpecialLinear.lieMatrix H * (((e) g)⁻¹).val := by
  let ρ : MatrixRepresentation (group F) (Fin 2) :=
    SpecialLinear.inclusion (Fin 2) (CommRingCat.of F)
  have h := ρ.tangentMatrix_conjugation K g H.toMul
  rw [MatrixRepresentation.affineMatrix_apply, SpecialLinear.affinePointsEquiv_inclusion] at h
  exact h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The rational tangent and its geometric transporters for a quadratic orbit. -/
theorem exists_realization [NeZero (2 : K)] (b : Parameter F) (hb : QuadraticOrbit F b) :
    ∃ y : RationalLie.Space (group F), Realizes F b y := by
  obtain ⟨y, hy⟩ := SpecialLinear.exists_lieMatrix_eq (R := CommRingCat.of F)
    (companion (LocalField.uniformizer F)) (companion_trace _)
  refine ⟨y, hy, ?_⟩
  intro X hX x Y
  have hx : x ^ 2 = d := (hb.2.1 X).mp hX
  have hn : x ≠ 0 := root_ne_zero F hx
  have hY : SpecialLinear.lieMatrix Y = companion (x ^ 2) := by
    rw [show Y = (GeometricLie.extend K (group F) y).val from rfl, extend_matrix, hy, hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [companion, Algebra.ofId_apply]
  refine ⟨fun Z => by rw [slice_iff x Z, hY], ?_⟩
  obtain ⟨H, hH⟩ := SpecialLinear.exists_lieMatrix_eq (R := CommRingCat.of F)
    (cartan x) (cartan_trace x)
  let C : Matrix.SpecialLinearGroup (Fin 2) K := ⟨lift x, lift_det x⟩
  refine ⟨H, (e).symm C, hH, congrArg Subtype.val ((e).apply_symm_apply C), ?_,
    fun σ hs => sign_transition hn σ hs⟩
  apply SpecialLinear.lieMatrix_injective (R := CommRingCat.of F) (A := K)
  rw [adjoint_matrix, MulEquiv.apply_symm_apply, hH, hY]
  have hC : C.val * cartan x = companion (x ^ 2) * C.val := intertwine hn
  rw [hC, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

end Descent

/-- The quadratic integral parameter has a rational companion tangent even though
none of its split Cartan representatives is rational. -/
theorem quadraticDescent : QuadraticDescentStatement.{u} := by
  intro F _ _ _ _ h2
  have hK : NeZero (2 : SeparableClosure F) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F (SeparableClosure F))).mpr h2.out⟩
  have : NeZero ((2 : ℕ) : SeparableClosure F) := ⟨by simpa using hK.out⟩
  obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq
    (algebraMap F (SeparableClosure F) (LocalField.uniformizer F)) 2
  obtain ⟨b, hb⟩ := quadratic_parameter F hx
  obtain ⟨y, hy⟩ := exists_realization b hb
  exact ⟨b, y, hb, hy⟩

end Langlands.Endoscopy.Weighted.KostantAOne
