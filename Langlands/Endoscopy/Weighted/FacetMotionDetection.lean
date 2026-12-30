import Langlands.Endoscopy.Weighted.FacetMotionFibre
import Langlands.Endoscopy.Weighted.FacetOriginSpecial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Finitely many torsion tests for simultaneous cocharacter transport -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F

/-- A primitive unit of arbitrarily large order invertible in the valuation ring. -/
private theorem primitiveUnit_above (B : TameFrame A) (m : ℕ) :
    ∃ (n : ℕ) (u : Oˣ), m < n ∧ IsUnit (n : O) ∧
      IsPrimitiveRoot (Units.map (sepClosureIntegers F).subtype.toMonoidHom u) n := by
  let n := m * ringChar k + 1
  have hmn : m < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite k)))
  have hn : IsUnit (n : O) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro he
    have h := congrArg B.extensionIntegersResidue he
    rw [map_zero, map_natCast, map_natCast, show n = m * ringChar k + 1 from rfl,
      Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero _ (ringChar k), mul_zero,
      zero_add, Nat.cast_one] at h
    exact one_ne_zero h
  have : NeZero (n : K) := by
    have h := (hn.map (algebraMap O K)).ne_zero
    rw [map_natCast] at h
    exact ⟨h⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζO : ζ ∈ sepClosureIntegers F := by
    rcases (sepClosureIntegers F).mem_or_inv_mem ζ with h | h
    · exact h
    · have he : ζ = ζ⁻¹ ^ (n - 1) := by
        rw [inv_pow]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ', Nat.sub_add_cancel (by omega), hζ.pow_eq_one]
      rw [he]
      exact pow_mem h _
  let z : O := ⟨ζ, hζO⟩
  have hz : z ^ n = 1 := Subtype.ext hζ.pow_eq_one
  have hu := IsUnit.of_pow_eq_one hz (by omega)
  refine ⟨n, hu.unit, hmn, hn, IsPrimitiveRoot.coe_units_iff.mp ?_⟩
  exact hζ

open SplitExistence ChevalleyIntegral
open Matrix (GeneralLinearGroup)
attribute [local instance] originAffineExtension

namespace OriginMatrices

variable (T : OriginMatrices C S)

/-- Matrix coordinates after removing the inner conjugation of the chart. -/
def motionMatrix (g : GeometricLie.Points K C.G) : GeneralLinearGroup (Fin T.n) K :=
  modelMatrix (p := C.originPin) T.generic
    ((Lie.affineBaseChangeEquiv F K C.G K).symm (MulAut.conj C.g⁻¹ g))

theorem motionMatrix_injective : Function.Injective T.motionMatrix := by
  intro g g' h
  let e := (C.originPin.chevalleyIso T.generic).groupIso
  have : Mono T.generic.i.hom.hom := T.generic.mono_i
  apply (MulAut.conj C.g⁻¹).injective
  apply (Lie.affineBaseChangeEquiv F K C.G K).symm.injective
  apply (Lie.postIso e K).symm.injective
  apply (cancel_mono T.generic.i.hom.hom).mp
  apply (GeneralLinear.affinePointsEquiv (Fin T.n) (CommRingCat.of K)
    (CommAlgCat.of K K)).injective
  unfold motionMatrix modelMatrix at h
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc] at h
  exact h

theorem motionMatrix_mul (g h : GeometricLie.Points K C.G) :
    T.motionMatrix (g * h) = T.motionMatrix g * T.motionMatrix h := by
  simp only [motionMatrix, map_mul, modelMatrix_mul]

theorem motionMatrix_direction (l : D.X →ₗ[ℤ] ℤ) (u : Kˣ) :
    (T.motionMatrix (C.point (C.directionPoint l u))).val =
      Matrix.diagonal (fun i => ((u ^ l (T.weight i) : Kˣ) : K)) := by
  have hc (a : GeometricLie.Points K C.G) : MulAut.conj C.g⁻¹ (C.g * a * C.g⁻¹) = a := by
    rw [MulAut.conj_apply, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  rw [motionMatrix, Chart.point, hc, MulEquiv.symm_apply_apply]
  change (modelMatrix (p := C.originPin) T.generic
    (C.directionPoint l u ≫ C.originPin.inclusion.hom.hom)).val = _
  rw [modelMatrix_torus]
  apply congrArg Matrix.diagonal
  funext i
  have he := C.characterValue_directionPoint l u (T.weight i)
  rw [weight, C.L.weight.apply_symm_apply] at he
  exact congrArg Units.val he

private theorem motion_entry_iff (g : GeometricLie.Points K C.G) (l l' : D.X →ₗ[ℤ] ℤ)
    (u : Kˣ) :
    g * C.point (C.directionPoint l u) = C.point (C.directionPoint l' u) * g ↔
    ∀ i j, (T.motionMatrix g).val i j ≠ 0 → u ^ l (T.weight j) = u ^ l' (T.weight i) := by
  rw [← T.motionMatrix_injective.eq_iff, motionMatrix_mul, motionMatrix_mul,
    ← Units.val_inj, Units.val_mul, Units.val_mul, motionMatrix_direction, motionMatrix_direction]
  constructor
  · intro h i j hij
    have e := congrArg (fun M : Matrix (Fin T.n) (Fin T.n) K => M i j) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    rw [mul_comm _ ((T.motionMatrix g).val i j)] at e
    exact Units.ext (mul_left_cancel₀ hij e)
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : (T.motionMatrix g).val i j = 0
    · rw [hij, zero_mul, mul_zero]
    rw [h i j hij, mul_comm]

/-- Choose one witness per matrix entry forbidden by the family `L`. A common
large order ensures that each chosen witness is detected at one unit. -/
theorem exists_motionTests (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop) :
    ∃ (J : Set (Fin T.n × Fin T.n)) (l l' : J → (D.X →ₗ[ℤ] ℤ)) (n : ℕ) (u : Oˣ),
      (∀ i, L (l i) (l' i)) ∧ IsUnit (n : O) ∧
      let s := Units.map (sepClosureIntegers F).subtype.toMonoidHom u
      s ^ n = 1 ∧ ∀ g : GeometricLie.Points K C.G,
        (∀ i, g * C.point (C.directionPoint (l i) s) = C.point (C.directionPoint (l' i) s) * g) →
        ∀ p q, L p q → C.TransportsPair g p q := by
  classical
  let J : Set (Fin T.n × Fin T.n) := {ij | ∃ p q, L p q ∧ p (T.weight ij.2) ≠ q (T.weight ij.1)}
  have hj (j : J) : ∃ p q, L p q ∧ p (T.weight j.val.2) ≠ q (T.weight j.val.1) := j.property
  choose l l' hl hd using hj
  let d (j : J) := l j (T.weight j.val.2) - l' j (T.weight j.val.1)
  let m := Finset.univ.sup (fun j : J => (d j).natAbs)
  obtain ⟨n, u, hn, hu, hs⟩ := primitiveUnit_above B m
  let s := Units.map (sepClosureIntegers F).subtype.toMonoidHom u
  refine ⟨J, l, l', n, u, hl, hu, hs.pow_eq_one, ?_⟩
  intro g hg p q hp t
  apply mul_inv_eq_iff_eq_mul.mpr
  apply (T.motion_entry_iff g p q t).mpr
  intro i j hij
  suffices h : p (T.weight j) = q (T.weight i) by rw [h]
  by_contra he
  let ij : J := ⟨(i, j), p, q, hp, he⟩
  have hpow : s ^ d ij = 1 := by
    have h := (T.motion_entry_iff g (l ij) (l' ij) s).mp (hg ij) i j hij
    change s ^ (l ij (T.weight j) - l' ij (T.weight i)) = 1
    rw [zpow_sub, h, mul_inv_cancel]
  have hle := Int.natAbs_le_of_dvd_ne_zero ((hs.zpow_eq_one_iff_dvd _).mp hpow)
    (sub_ne_zero.mpr (hd ij))
  rw [Int.natAbs_natCast] at hle
  have hjm : (d ij).natAbs ≤ m := Finset.le_sup (f := fun j : J => (d j).natAbs)
    (Finset.mem_univ ij)
  exact (not_le_of_gt hn) (hle.trans hjm)

end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
