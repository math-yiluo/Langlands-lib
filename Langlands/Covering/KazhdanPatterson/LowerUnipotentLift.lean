import Langlands.Covering.KazhdanPatterson.SplitBruhatRankOne
import Langlands.Group.GL.UpperBruhatCells

/-! # The canonical lift of the lower-unipotent subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (monomialRepresentative permutation weylLong)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective transvection transvection_add)

section Roots

variable {n : ℕ} {F : Type*} [Field F]

/-- The lower-unipotent subgroup of the actual special linear group. -/
def slLowerUnipotent (n : ℕ) (F : Type*) [Field F] : Subgroup (SpecialLinearGroup (Fin n) F) :=
  (GeneralLinear.lowerUnipotent n F).comap toGL

theorem mem_slLowerUnipotent_iff (g : SpecialLinearGroup (Fin n) F) :
    g ∈ slLowerUnipotent n F ↔ (∀ i j : Fin n, i < j → g i j = 0) ∧ ∀ i : Fin n, g i i = 1 :=
  GeneralLinear.mem_lowerUnipotent_iff n F (toGL g)

theorem mem_slUpperUnipotent_iff (g : SpecialLinearGroup (Fin n) F) :
    g ∈ slUpperUnipotent n F ↔ (∀ i j : Fin n, j < i → g i j = 0) ∧ ∀ i : Fin n, g i i = 1 :=
  GeneralLinear.mem_upperUnipotent_iff n F (toGL g)

private theorem transvection_apply_of_ne {i j : Fin n} (hij : i ≠ j) (a : F) {k l : Fin n}
    (hkl : ¬ (i = k ∧ j = l)) : (transvection hij a : Matrix (Fin n) (Fin n) F) k l =
      (1 : Matrix (Fin n) (Fin n) F) k l := by
  simp [Matrix.SpecialLinearGroup.transvection_coe, hkl]

theorem transvection_mem_slUpperUnipotent {i j : Fin n} (hij : i < j) (a : F) :
    transvection hij.ne a ∈ slUpperUnipotent n F := by
  rw [mem_slUpperUnipotent_iff]
  refine ⟨fun k l hlk => ?_, fun k => ?_⟩
  · rw [transvection_apply_of_ne hij.ne a (by rintro ⟨rfl, rfl⟩; exact hij.not_gt hlk),
      Matrix.one_apply_ne hlk.ne']
  · rw [transvection_apply_of_ne hij.ne a (by rintro ⟨rfl, h⟩; exact hij.ne h.symm),
      Matrix.one_apply_eq]

theorem transvection_mem_slLowerUnipotent {i j : Fin n} (hij : j < i) (a : F) :
    transvection hij.ne' a ∈ slLowerUnipotent n F := by
  rw [mem_slLowerUnipotent_iff]
  refine ⟨fun k l hkl => ?_, fun k => ?_⟩
  · rw [transvection_apply_of_ne hij.ne' a (by rintro ⟨rfl, rfl⟩; exact hij.not_gt hkl),
      Matrix.one_apply_ne hkl.ne]
  · rw [transvection_apply_of_ne hij.ne' a (by rintro ⟨rfl, h⟩; exact hij.ne h),
      Matrix.one_apply_eq]

/-- The root subgroup of an upper root, as a homomorphism into the upper-unipotent subgroup. -/
def upperRootHom {i j : Fin n} (hij : i < j) : Multiplicative F →* slUpperUnipotent n F where
  toFun a := ⟨transvection hij.ne a.toAdd, transvection_mem_slUpperUnipotent hij a.toAdd⟩
  map_one' := Subtype.ext (Matrix.SpecialLinearGroup.transvection_coeff_zero hij.ne)
  map_mul' a b := Subtype.ext (transvection_add hij.ne a.toAdd b.toAdd)

/-- The root subgroup of a lower root, as a homomorphism into the lower-unipotent subgroup. -/
def lowerRootHom {i j : Fin n} (hij : j < i) : Multiplicative F →* slLowerUnipotent n F where
  toFun a := ⟨transvection hij.ne' a.toAdd, transvection_mem_slLowerUnipotent hij a.toAdd⟩
  map_one' := Subtype.ext (Matrix.SpecialLinearGroup.transvection_coeff_zero hij.ne')
  map_mul' a b := Subtype.ext (transvection_add hij.ne' a.toAdd b.toAdd)

@[simp]
theorem upperRootHom_val {i j : Fin n} (hij : i < j) (a : Multiplicative F) :
    (upperRootHom hij a).val = transvection hij.ne a.toAdd := rfl

@[simp]
theorem lowerRootHom_val {i j : Fin n} (hij : j < i) (a : Multiplicative F) :
    (lowerRootHom hij a).val = transvection hij.ne' a.toAdd := rfl

end Roots

section LongWeyl

variable {r : ℕ} {F : Type*} [Field F]

/-- Conjugation by the long Weyl matrix carries lower-unipotent matrices to upper-unipotent ones. -/
theorem weylMatrix_revPerm_conj_mem_upper {a : SpecialLinearGroup (Fin (r + 1)) F}
    (ha : a ∈ slLowerUnipotent (r + 1) F) :
    weylMatrix Fin.revPerm * a * (weylMatrix Fin.revPerm)⁻¹ ∈ slUpperUnipotent (r + 1) F := by
  obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) (Fin.revPerm : Equiv.Perm (Fin (r + 1)))
  have hD : diagonalUnits d * toGL a * (diagonalUnits d)⁻¹ ∈ GeneralLinear.lowerUnipotent (r + 1) F := by
    rw [← map_inv, GeneralLinear.mem_lowerUnipotent_iff]
    have hA := (mem_slLowerUnipotent_iff a).mp ha
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [diagonalUnits_mul_mul_apply]
      change (d i : F) * a i j * _ = 0
      rw [hA.1 i j hij, mul_zero, zero_mul]
    · rw [diagonalUnits_mul_mul_apply]
      change (d i : F) * a i i * ((d⁻¹ i : Fˣ) : F) = 1
      rw [hA.2 i, mul_one, Pi.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  change toGL (weylMatrix Fin.revPerm * a * (weylMatrix Fin.revPerm)⁻¹) ∈
    GeneralLinear.upperUnipotent (r + 1) F
  rw [map_mul, map_mul, map_inv, hd, monomialRepresentative]
  have h := hD
  change MulAut.conj (weylLong (r + 1) F) (diagonalUnits d * toGL a * (diagonalUnits d)⁻¹) ∈
    GeneralLinear.upperUnipotent (r + 1) F at h
  rw [MulAut.conj_apply] at h
  convert h using 1
  rw [weylLong]
  group

variable {W : Type*} [Group W] {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- A chosen lift of the long Weyl matrix. -/
def longWeylLift : W := (hq (weylMatrix Fin.revPerm)).choose

theorem longWeylLift_projects : q (longWeylLift hq) = weylMatrix Fin.revPerm :=
  (hq _).choose_spec

/-- Long-Weyl conjugation from the lower- to the upper-unipotent subgroup. -/
def lowerToUpperUnipotent : slLowerUnipotent (r + 1) F →* slUpperUnipotent (r + 1) F :=
  ((MulAut.conj (weylMatrix (F := F) Fin.revPerm)).toMonoidHom.comp
    (slLowerUnipotent (r + 1) F).subtype).codRestrict _
    fun a => weylMatrix_revPerm_conj_mem_upper a.property

theorem lowerToUpperUnipotent_val (a : slLowerUnipotent (r + 1) F) :
    (lowerToUpperUnipotent a).val = weylMatrix Fin.revPerm * a.val * (weylMatrix Fin.revPerm)⁻¹ :=
  rfl

/-- The canonical lift of the lower-unipotent subgroup: the upper lift transported by a lift of
the long Weyl matrix. -/
def splitLowerHom : slLowerUnipotent (r + 1) F →* W :=
  (MulAut.conj (longWeylLift hq)⁻¹).toMonoidHom.comp
    ((splitUpperHom e hq he hc hk).comp lowerToUpperUnipotent)

theorem splitUpperHom_projects' (a : slUpperUnipotent (r + 1) F) :
    q (splitUpperHom e hq he hc hk a) = a.val :=
  (slUpperUnipotentSplitting e he q hq hc hk).default.property a

theorem splitLowerHom_projects (a : slLowerUnipotent (r + 1) F) :
    q (splitLowerHom e hq he hc hk a) = a.val := by
  change q ((longWeylLift hq)⁻¹ * splitUpperHom e hq he hc hk (lowerToUpperUnipotent a) *
    (longWeylLift hq)⁻¹⁻¹) = a.val
  simp only [map_mul, map_inv, inv_inv, splitUpperHom_projects', lowerToUpperUnipotent_val,
    longWeylLift_projects]
  group

/-- The upper lift respects every conjugation between upper-unipotent matrices coming from
the cover. -/
theorem splitUpperHom_mul_eq_mul (a b : slUpperUnipotent (r + 1) F) (g : W)
    (h : a.val * q g = q g * b.val) :
    splitUpperHom e hq he hc hk a * g = g * splitUpperHom e hq he hc hk b :=
  unipotentLift_mul_eq_mul e he hc hk _ (splitUpperHom_projects' e hq he hc hk) a b g h

/-- The lower lift respects every conjugation between lower-unipotent matrices coming from
the cover. -/
theorem splitLowerHom_mul_eq_mul (a b : slLowerUnipotent (r + 1) F) (g : W)
    (h : a.val * q g = q g * b.val) :
    splitLowerHom e hq he hc hk a * g = g * splitLowerHom e hq he hc hk b := by
  let w := longWeylLift (F := F) hq
  let g' := w * g * w⁻¹
  have h' : (lowerToUpperUnipotent a).val * q g' = q g' * (lowerToUpperUnipotent b).val := by
    rw [lowerToUpperUnipotent_val, lowerToUpperUnipotent_val, map_mul, map_mul, map_inv,
      longWeylLift_projects]
    calc
      _ = weylMatrix Fin.revPerm * (a.val * q g) * (weylMatrix Fin.revPerm)⁻¹ := by group
      _ = weylMatrix Fin.revPerm * (q g * b.val) * (weylMatrix Fin.revPerm)⁻¹ := by rw [h]
      _ = _ := by group
  have hs := splitUpperHom_mul_eq_mul e hq he hc hk _ _ g' h'
  change w⁻¹ * splitUpperHom e hq he hc hk (lowerToUpperUnipotent a) * w⁻¹⁻¹ * g =
    g * (w⁻¹ * splitUpperHom e hq he hc hk (lowerToUpperUnipotent b) * w⁻¹⁻¹)
  calc
    _ = w⁻¹ * (splitUpperHom e hq he hc hk (lowerToUpperUnipotent a) * g') * w := by
      simp only [g', inv_inv]; group
    _ = w⁻¹ * (g' * splitUpperHom e hq he hc hk (lowerToUpperUnipotent b)) * w := by rw [hs]
    _ = _ := by simp only [g', inv_inv]; group

/-- On an upper root group the upper lift is the canonical power lift. -/
theorem splitUpperHom_upperRootHom {i j : Fin (r + 1)} (hij : i < j) (a : F) :
    splitUpperHom e hq he hc hk (upperRootHom hij (Multiplicative.ofAdd a)) =
      transvectionPowerLift e hq hij.ne a :=
  (transvectionPowerLift_eq_of_hom e hq hc hk he hij.ne
    ((splitUpperHom e hq he hc hk).comp (upperRootHom hij))
    (fun _ => splitUpperHom_projects' e hq he hc hk _) a).symm

/-- On a lower root group the lower lift is the canonical power lift. -/
theorem splitLowerHom_lowerRootHom {i j : Fin (r + 1)} (hij : j < i) (a : F) :
    splitLowerHom e hq he hc hk (lowerRootHom hij (Multiplicative.ofAdd a)) =
      transvectionPowerLift e hq hij.ne' a :=
  (transvectionPowerLift_eq_of_hom e hq hc hk he hij.ne'
    ((splitLowerHom e hq he hc hk).comp (lowerRootHom hij))
    (fun _ => splitLowerHom_projects e hq he hc hk _) a).symm

end LongWeyl

end Langlands.KazhdanPatterson
