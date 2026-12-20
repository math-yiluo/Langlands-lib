import Langlands.Endoscopy.Classical.EvenOrthogonalWingModel
import Langlands.Endoscopy.Classical.EvenOrthogonalNormLattice

/-!
# The compact model of a nonsplit even orthogonal flag

For a discriminant `d` without square root the binary plane of the matrix model of
`SO_{2m+2}` is anisotropic. The vectors with integral coordinates off the plane whose plane
coordinates `(x, y)` satisfy `x ² - d y ² ∈ 𝒪` form a compact open lattice `normVectors`,
and its stabilizer `normModel` in the matrix model is a compact open subgroup. Every standard
flag has no wing, and its long representative is a signed permutation fixing both plane
coordinates, so it lies in `normModel`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks ValuativeRel
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

section Lattice

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

variable (m) in
/-- The lattice of vectors with integral coordinates off the binary plane whose plane
coordinates lie in the norm-integral lattice `normPlane d`. -/
def normVectors (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) : AddSubgroup (Coord m → F) where
  carrier := {v | (∀ y, y ≠ mid m → y ≠ mid' m → v y ∈ (valuation F).integer) ∧
    (v (mid m), v (mid' m)) ∈ normPlane d}
  zero_mem' := ⟨fun _ _ _ => (valuation F).integer.zero_mem, normPlane.zero_mem d⟩
  add_mem' hv hw :=
    ⟨fun y h h' => (valuation F).integer.add_mem (hv.1 y h h') (hw.1 y h h'),
      normPlane.add_mem d hd hv.2 hw.2⟩
  neg_mem' hv :=
    ⟨fun y h h' => (valuation F).integer.neg_mem (hv.1 y h h'), normPlane.neg_mem d hv.2⟩

theorem mem_normVectors {d : F} {hd : ∀ r : F, r ^ 2 ≠ d} {v : Coord m → F} :
    v ∈ normVectors m d hd ↔
      (∀ y, y ≠ mid m → y ≠ mid' m → v y ∈ (valuation F).integer) ∧
        (v (mid m), v (mid' m)) ∈ normPlane d :=
  Iff.rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ne_zero_of_forall_sq_ne {d : F} (hd : ∀ r : F, r ^ 2 ≠ d) : d ≠ 0 := by
  rintro rfl
  exact hd 0 (zero_pow two_ne_zero)

variable (m) in
/-- A nonzero multiple of every integral vector lies in `normVectors`. -/
theorem exists_smul_mem_normVectors (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    ∃ a : F, a ≠ 0 ∧ ∀ w : Coord m → F, (∀ y, w y ∈ (valuation F).integer) →
      a • w ∈ normVectors m d hd := by
  have hd0 := ne_zero_of_forall_sq_ne hd
  by_cases hv : valuation F d ≤ 1
  · refine ⟨1, one_ne_zero, fun w hw => ?_⟩
    rw [one_smul]
    refine ⟨fun y _ _ => hw y, ?_⟩
    change w (mid m) ^ 2 - d * w (mid' m) ^ 2 ∈ (valuation F).integer
    exact sub_mem (pow_mem (hw _) 2) (mul_mem hv (pow_mem (hw _) 2))
  · have hi : d⁻¹ ∈ (valuation F).integer := by
      change valuation F d⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hv))
    refine ⟨d⁻¹, inv_ne_zero hd0, fun w hw => ⟨fun y _ _ => mul_mem hi (hw y), ?_⟩⟩
    change (d⁻¹ * w (mid m)) ^ 2 - d * (d⁻¹ * w (mid' m)) ^ 2 ∈ (valuation F).integer
    rw [show (d⁻¹ * w (mid m)) ^ 2 - d * (d⁻¹ * w (mid' m)) ^ 2 =
      d⁻¹ * (d⁻¹ * w (mid m) ^ 2) - d⁻¹ * w (mid' m) ^ 2 by field_simp]
    exact sub_mem (mul_mem hi (mul_mem hi (pow_mem (hw _) 2))) (mul_mem hi (pow_mem (hw _) 2))

variable (m) in
/-- A nonzero multiple of every vector of `normVectors` is integral. -/
theorem exists_mul_mem_of_mem_normVectors [NeZero (2 : F)] (d : F)
    (hd : ∀ r : F, r ^ 2 ≠ d) :
    ∃ b : F, b ≠ 0 ∧ ∀ v ∈ normVectors m d hd, ∀ y, b * v y ∈ (valuation F).integer := by
  have hd0 := ne_zero_of_forall_sq_ne hd
  have h2 : (2 : F) ∈ (valuation F).integer := by
    rw [← one_add_one_eq_two]
    exact add_mem (one_mem _) (one_mem _)
  have h20 : (2 : F) ≠ 0 := two_ne_zero
  by_cases hv : valuation F d ≤ 1
  · have hdO : d ∈ (valuation F).integer := hv
    refine ⟨2 * d, mul_ne_zero h20 hd0, fun v hv' y => ?_⟩
    by_cases h₁ : y = mid m
    · subst h₁
      rw [mul_comm 2 d, mul_assoc]
      exact mul_mem hdO (normPlane.trace_mem d hd hv'.2)
    by_cases h₂ : y = mid' m
    · subst h₂
      have hm : (d * v (mid' m), v (mid m)) ∈ normPlane d := by
        change (d * v (mid' m)) ^ 2 - d * v (mid m) ^ 2 ∈ (valuation F).integer
        rw [show (d * v (mid' m)) ^ 2 - d * v (mid m) ^ 2 =
          -(d * (v (mid m) ^ 2 - d * v (mid' m) ^ 2)) by ring]
        exact neg_mem (mul_mem hdO hv'.2)
      rw [mul_assoc]
      exact normPlane.trace_mem d hd hm
    · exact mul_mem (mul_mem h2 hdO) (hv'.1 y h₁ h₂)
  · have hi : d⁻¹ ∈ (valuation F).integer := by
      change valuation F d⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hv))
    refine ⟨2, h20, fun v hv' y => ?_⟩
    by_cases h₁ : y = mid m
    · subst h₁
      exact normPlane.trace_mem d hd hv'.2
    by_cases h₂ : y = mid' m
    · subst h₂
      have hm : (v (mid' m), v (mid m) * d⁻¹) ∈ normPlane d := by
        change v (mid' m) ^ 2 - d * (v (mid m) * d⁻¹) ^ 2 ∈ (valuation F).integer
        rw [show v (mid' m) ^ 2 - d * (v (mid m) * d⁻¹) ^ 2 =
          -(d⁻¹ * (v (mid m) ^ 2 - d * v (mid' m) ^ 2)) by field_simp; ring]
        exact neg_mem (mul_mem hi hv'.2)
      exact normPlane.trace_mem d hd hm
    · exact mul_mem h2 (hv'.1 y h₁ h₂)

theorem isOpen_normVectors (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    IsOpen (normVectors m d hd : Set (Coord m → F)) := by
  obtain ⟨a, ha, hsub⟩ := exists_smul_mem_normVectors m d hd
  have hO : IsOpen ((valuation F).integer : Set F) := (valuation F).isOpen_integer
  have hU : IsOpen {w : Coord m → F | ∀ y, a⁻¹ * w y ∈ (valuation F).integer} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun y => hO.preimage (continuous_const.mul (continuous_apply y))
  apply AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
  refine Filter.mem_of_superset (hU.mem_nhds fun y => by simp) fun w hw => ?_
  have e : w = a • (a⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [e]
  exact hsub _ hw

theorem isClosed_normVectors (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    IsClosed (normVectors m d hd : Set (Coord m → F)) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_normVectors d hd)

variable (m) in
/-- The matrices mapping `normVectors m d hd` into itself. -/
def normEndomorphisms (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    Submonoid (Matrix (Coord m) (Coord m) F) where
  carrier := {X | ∀ v ∈ normVectors m d hd, X *ᵥ v ∈ normVectors m d hd}
  one_mem' v hv := by
    rw [Matrix.one_mulVec]
    exact hv
  mul_mem' {X Y} hX hY v hv := by
    rw [← Matrix.mulVec_mulVec]
    exact hX _ (hY v hv)

theorem mem_normEndomorphisms {d : F} {hd : ∀ r : F, r ^ 2 ≠ d}
    {X : Matrix (Coord m) (Coord m) F} :
    X ∈ normEndomorphisms m d hd ↔ ∀ v ∈ normVectors m d hd, X *ᵥ v ∈ normVectors m d hd :=
  Iff.rfl

/-- A matrix whose entries are small compared with the two bounds of `normVectors` maps
`normVectors` into itself. -/
theorem mulVec_mem_normVectors_of_small {d : F} {hd : ∀ r : F, r ^ 2 ≠ d} {a b : F}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ w : Coord m → F, (∀ y, w y ∈ (valuation F).integer) → a • w ∈ normVectors m d hd)
    (hb : ∀ v ∈ normVectors m d hd, ∀ y, b * v y ∈ (valuation F).integer)
    {E : Matrix (Coord m) (Coord m) F} (hE : ∀ i j, (a * b)⁻¹ * E i j ∈ (valuation F).integer)
    {v : Coord m → F} (hv : v ∈ normVectors m d hd) : E *ᵥ v ∈ normVectors m d hd := by
  have e : E *ᵥ v = a • fun x => ∑ y, (a * b)⁻¹ * E x y * (b * v y) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  rw [e]
  exact ha _ fun x => sum_mem fun y _ => mul_mem (hE x y) (hb v hv y)

theorem isOpen_normEndomorphisms [NeZero (2 : F)] (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    IsOpen (normEndomorphisms m d hd : Set (Matrix (Coord m) (Coord m) F)) := by
  obtain ⟨a, ha0, ha⟩ := exists_smul_mem_normVectors m d hd
  obtain ⟨b, hb0, hb⟩ := exists_mul_mem_of_mem_normVectors m d hd
  have hO : IsOpen ((valuation F).integer : Set F) := (valuation F).isOpen_integer
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hU : IsOpen ((fun Y : Matrix (Coord m) (Coord m) F => (a * b)⁻¹ • (Y - X)) ⁻¹'
      ((valuation F).integer : Set F).matrix) :=
    hO.matrix.preimage (by fun_prop)
  refine Filter.mem_of_superset (hU.mem_nhds fun i j => by simp) fun Y hY => ?_
  intro v hv
  have e : Y *ᵥ v = X *ᵥ v + (Y - X) *ᵥ v := by
    rw [Matrix.sub_mulVec]
    abel
  rw [e]
  exact add_mem (hX v hv) (mulVec_mem_normVectors_of_small ha0 hb0 ha hb (fun i j => hY i j) hv)

theorem isCompact_normEndomorphisms [NeZero (2 : F)] (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    IsCompact (normEndomorphisms m d hd : Set (Matrix (Coord m) (Coord m) F)) := by
  obtain ⟨a, ha0, ha⟩ := exists_smul_mem_normVectors m d hd
  obtain ⟨b, hb0, hb⟩ := exists_mul_mem_of_mem_normVectors m d hd
  have hK : IsCompact ((valuation F).integer : Set F) :=
    IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hC : IsCompact ((fun Z : Matrix (Coord m) (Coord m) F => (a * b)⁻¹ • Z) ''
      ((valuation F).integer : Set F).matrix) :=
    hK.matrix.image (continuous_const_smul _)
  have hΛ := isClosed_normVectors (m := m) d hd
  have hclosed : IsClosed (normEndomorphisms m d hd : Set (Matrix (Coord m) (Coord m) F)) := by
    have e : (normEndomorphisms m d hd : Set (Matrix (Coord m) (Coord m) F)) =
        ⋂ v ∈ (normVectors m d hd : Set (Coord m → F)),
          (fun X : Matrix (Coord m) (Coord m) F => X *ᵥ v) ⁻¹'
            (normVectors m d hd : Set (Coord m → F)) := by
      ext X
      simp only [Set.mem_iInter]
      rfl
    rw [e]
    exact isClosed_biInter fun v _ => hΛ.preimage (continuous_id.matrix_mulVec continuous_const)
  refine hC.of_isClosed_subset hclosed fun X hX => ⟨(a * b) • X, fun i j => ?_, ?_⟩
  · have hj : a • (Pi.single j 1 : Coord m → F) ∈ normVectors m d hd := by
      refine ha _ fun y => ?_
      by_cases e : y = j
      · subst e
        rw [Pi.single_eq_same]
        exact one_mem _
      · rw [Pi.single_eq_of_ne e]
        exact zero_mem _
    have h := hb _ (hX _ hj) i
    have e : (X *ᵥ (a • (Pi.single j 1 : Coord m → F))) i = X i j * a := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e] at h
    change a * b * X i j ∈ (valuation F).integer
    rw [show a * b * X i j = b * (X i j * a) by ring]
    exact h
  · change (a * b)⁻¹ • ((a * b) • X) = X
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero ha0 hb0), one_smul]

/-- A signed permutation fixing both plane coordinates maps `normVectors` into itself. -/
theorem monomial_mem_normEndomorphisms (d : F) (hd : ∀ r : F, r ^ 2 ≠ d)
    {σ : Equiv.Perm (Coord m)} {c : Coord m → Fˣ} (h : IsPlaneSigned σ c) :
    (monomial σ c : Matrix (Coord m) (Coord m) F) ∈ normEndomorphisms m d hd := by
  intro v hv
  have hsq : ∀ y (t : F), ((c y : F) * t) ^ 2 = t ^ 2 := by
    intro y t
    rcases h.sign y with e | e <;> simp [e]
  refine ⟨fun x hx hx' => ?_, ?_⟩
  · rw [monomial_mulVec_apply]
    have hy := hv.1 _ (h.symm_ne_mid hx) (h.symm_ne_mid' hx')
    rcases h.sign (σ.symm x) with e | e <;> rw [e]
    · simpa using hy
    · simpa using hy
  · change ((monomial σ c : Matrix (Coord m) (Coord m) F) *ᵥ v) (mid m) ^ 2 -
      d * ((monomial σ c : Matrix (Coord m) (Coord m) F) *ᵥ v) (mid' m) ^ 2 ∈
        (valuation F).integer
    rw [monomial_mulVec_apply, monomial_mulVec_apply, h.symm_mid, h.symm_mid', hsq, hsq]
    exact hv.2

/-- A signed permutation fixing both plane coordinates stabilizes `normVectors`. -/
theorem monomial_mem_units_normEndomorphisms (d : F) (hd : ∀ r : F, r ^ 2 ≠ d)
    {σ : Equiv.Perm (Coord m)} {c : Coord m → Fˣ} (h : IsPlaneSigned σ c) :
    monomial σ c ∈ (normEndomorphisms m d hd).units := by
  refine ⟨monomial_mem_normEndomorphisms d hd h, ?_⟩
  change (((monomial σ c)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) ∈
    normEndomorphisms m d hd
  rw [monomial_inv_eq]
  exact monomial_mem_normEndomorphisms d hd h.symm

end Lattice

open scoped PadicPoints

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) {d : F.Carrierˣ}

/-- The compact model of the matrix model of `SO_{2m+2}` for a discriminant without square
root: the stabilizer of the lattice `normVectors`. -/
def normModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) : Subgroup (points m d) :=
  (normEndomorphisms m d.val hd).units.comap (points m d).subtype

theorem isOpen_normModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) :
    IsOpen (normModel F m hd : Set (points m d)) :=
  (Submonoid.isOpen_units (isOpen_normEndomorphisms d.val hd)).preimage continuous_subtype_val

theorem isCompact_normModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) :
    IsCompact (normModel F m hd : Set (points m d)) :=
  (isClosed_points F m d).isClosedEmbedding_subtypeVal.isCompact_preimage
    (Submonoid.units_isCompact (isCompact_normEndomorphisms d.val hd))

variable {m}

/-- For a discriminant without square root the long representative of every flag lies in
`normModel`. -/
theorem long_mem_normModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) (s : StandardFlag m d) :
    (jacquetCell F s).long ∈ normModel F m hd := by
  rcases s with ⟨c, _ | r⟩
  · rw [normModel, Subgroup.mem_comap]
    change long (⟨c, none⟩ : StandardFlag m d) ∈ _
    have hl : long (⟨c, none⟩ : StandardFlag m d) = longMatrix F.Carrier c.widen := by
      simp [long, basis, turn, cells]
    rw [hl]
    exact monomial_mem_units_normEndomorphisms d.val hd (isPlaneSigned_longMatrix_widen c)
  · exact absurd r.2 (hd r.1)

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
