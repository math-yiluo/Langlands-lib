import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof

/-!
# The compact model of a split even orthogonal flag

For a split discriminant `d = r²` the stabilizer of the lattice spanned by the wing basis of
`r` is a compact open subgroup of the matrix model of `SO_{2m+2}`. For a flag with a wing this
is the integral model of the flag. For a flag without wing it contains the long
representative of the flag as well: that representative is a signed permutation matrix fixing
both coordinates of the binary plane, and conjugating such a matrix by the wing basis gives a
matrix with entries in `{-1, 0, 1}`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

section Plane

variable {m : ℕ}

/-- The inverse of a monomial matrix is the monomial matrix of the inverse permutation with
the inverse coefficients. -/
theorem monomial_inv_eq {R : Type u} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : Fin N → Rˣ) :
    (monomial σ c)⁻¹ = monomial σ.symm (fun y => (c (σ.symm y))⁻¹) := by
  apply Units.ext
  ext x y
  rw [monomial_inv_apply, monomial_apply]
  by_cases h : y = σ x
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right]
    intro hx
    exact h (by rw [hx, Equiv.apply_symm_apply])

/-- A monomial matrix applied to a vector. -/
theorem monomial_mulVec_apply {R : Type u} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : Fin N → Rˣ) (v : Fin N → R) (x : Fin N) :
    ((monomial σ c : Matrix (Fin N) (Fin N) R) *ᵥ v) x = c (σ.symm x) * v (σ.symm x) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ.symm x)]
  · rw [monomial_apply, ite_eq_left (σ.apply_symm_apply x).symm]
  · intro y _ hy
    rw [monomial_apply, ite_eq_right, zero_mul]
    intro h
    exact hy (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A signed permutation of the coordinates fixing both coordinates of the binary plane. -/
structure IsPlaneSigned {R : Type u} [CommRing R] (σ : Equiv.Perm (Coord m))
    (c : Coord m → Rˣ) : Prop where
  fix_mid : σ (mid m) = mid m
  fix_mid' : σ (mid' m) = mid' m
  sign : ∀ y, c y = 1 ∨ c y = -1

namespace IsPlaneSigned

variable {R : Type u} [CommRing R] {σ : Equiv.Perm (Coord m)} {c : Coord m → Rˣ}

theorem symm_mid (h : IsPlaneSigned σ c) : σ.symm (mid m) = mid m := by
  rw [Equiv.symm_apply_eq, h.fix_mid]

theorem symm_mid' (h : IsPlaneSigned σ c) : σ.symm (mid' m) = mid' m := by
  rw [Equiv.symm_apply_eq, h.fix_mid']

theorem symm_ne_mid (h : IsPlaneSigned σ c) {x : Coord m} (hx : x ≠ mid m) :
    σ.symm x ≠ mid m := by
  intro e
  apply hx
  rw [← h.fix_mid, ← e, Equiv.apply_symm_apply]

theorem symm_ne_mid' (h : IsPlaneSigned σ c) {x : Coord m} (hx : x ≠ mid' m) :
    σ.symm x ≠ mid' m := by
  intro e
  apply hx
  rw [← h.fix_mid', ← e, Equiv.apply_symm_apply]

/-- The inverse of a signed permutation fixing the binary plane is another one. -/
theorem symm (h : IsPlaneSigned σ c) :
    IsPlaneSigned σ.symm (fun y => (c (σ.symm y))⁻¹) where
  fix_mid := h.symm_mid
  fix_mid' := h.symm_mid'
  sign y := by
    show (c (σ.symm y))⁻¹ = 1 ∨ (c (σ.symm y))⁻¹ = -1
    rcases h.sign (σ.symm y) with e | e <;> rw [e] <;> simp

end IsPlaneSigned

variable {F : Type u} [Field F] [NeZero (2 : F)]

/-- Without wing the long matrix is a signed permutation fixing the binary plane: both plane
coordinates have label zero. -/
theorem isPlaneSigned_longMatrix_widen (c : Cuts m) :
    IsPlaneSigned (SplitBC.longPermOf .sp c.widen) (longCoeff F c.widen) where
  fix_mid := (longPerm_eq_self_iff _ _ (mid m)).mpr (cutLabel_widen_mid c)
  fix_mid' := (longPerm_eq_self_iff _ _ (mid' m)).mpr (cutLabel_widen_mid' c)
  sign := longCoeff_eq_or c.widen

/-- The entries of a matrix conjugated by a wing basis, through the coordinate changes. -/
theorem wingConj_apply {r : F} (hr : r ≠ 0) (M : Matrix (Coord m) (Coord m) F)
    (x y : Coord m) :
    ((((wingBasis m r hr)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) * M *
        (wingBasis m r hr : Matrix (Coord m) (Coord m) F)) x y =
      wingInvMap m r (M *ᵥ wingMap m r (Pi.single y 1)) x := by
  have h1 : (((wingBasis m r hr)⁻¹ : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) =
      LinearMap.toMatrix' (wingInvMap m r) := rfl
  have h2 : ((wingBasis m r hr : GeneralLinear _ F) : Matrix (Coord m) (Coord m) F) =
      LinearMap.toMatrix' (wingMap m r) := rfl
  have h3 : LinearMap.toMatrix' (wingInvMap m r) * M * LinearMap.toMatrix' (wingMap m r) =
      LinearMap.toMatrix' ((wingInvMap m r).comp ((Matrix.toLin' M).comp (wingMap m r))) := by
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      mul_assoc]
  rw [h1, h2, h3]
  rfl

/-- After the wing coordinate change, a signed permutation fixing the binary plane sends each
coordinate of a vector to plus or minus a coordinate of the vector. -/
theorem wingConj_monomial_eq {r : F} (hr : r ≠ 0) {σ : Equiv.Perm (Coord m)}
    {c : Coord m → Fˣ} (h : IsPlaneSigned σ c) (v : Coord m → F) (x : Coord m) :
    ∃ z, wingInvMap m r ((monomial σ c : Matrix (Coord m) (Coord m) F) *ᵥ wingMap m r v) x =
        v z ∨
      wingInvMap m r ((monomial σ c : Matrix (Coord m) (Coord m) F) *ᵥ wingMap m r v) x =
        -v z := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hne := mid_ne_mid' m
  set w := (monomial σ c : Matrix (Coord m) (Coord m) F) *ᵥ wingMap m r v with hw
  have w1 : w (mid m) = c (mid m) * ((v (mid m) + v (mid' m)) / 2) := by
    rw [hw, monomial_mulVec_apply, h.symm_mid, wingMap_apply, ite_eq_left rfl]
  have w2 : w (mid' m) = c (mid' m) * ((v (mid m) - v (mid' m)) / (2 * r)) := by
    rw [hw, monomial_mulVec_apply, h.symm_mid', wingMap_apply, ite_eq_right hne.symm, ite_eq_left rfl]
  rw [wingInvMap_apply]
  by_cases hx : x = mid m
  · rw [ite_eq_left hx, w1, w2]
    rcases h.sign (mid m) with h₁ | h₁ <;> rcases h.sign (mid' m) with h₂ | h₂ <;>
      simp only [h₁, h₂, Units.val_one, Units.val_neg]
    · exact ⟨mid m, Or.inl (by field_simp; ring)⟩
    · exact ⟨mid' m, Or.inl (by field_simp; ring)⟩
    · exact ⟨mid' m, Or.inr (by field_simp; ring)⟩
    · exact ⟨mid m, Or.inr (by field_simp; ring)⟩
  by_cases hx' : x = mid' m
  · rw [ite_eq_right hx, ite_eq_left hx', w1, w2]
    rcases h.sign (mid m) with h₁ | h₁ <;> rcases h.sign (mid' m) with h₂ | h₂ <;>
      simp only [h₁, h₂, Units.val_one, Units.val_neg]
    · exact ⟨mid' m, Or.inl (by field_simp; ring)⟩
    · exact ⟨mid m, Or.inl (by field_simp; ring)⟩
    · exact ⟨mid m, Or.inr (by field_simp; ring)⟩
    · exact ⟨mid' m, Or.inr (by field_simp; ring)⟩
  · rw [ite_eq_right hx, ite_eq_right hx', hw, monomial_mulVec_apply, wingMap_apply,
      ite_eq_right (h.symm_ne_mid hx), ite_eq_right (h.symm_ne_mid' hx')]
    rcases h.sign (σ.symm x) with h₃ | h₃ <;> rw [h₃]
    · exact ⟨σ.symm x, Or.inl (by simp)⟩
    · exact ⟨σ.symm x, Or.inr (by simp)⟩

/-- The entries of the wing conjugate of a signed permutation fixing the binary plane lie in
every subring. -/
theorem wingConj_monomial_apply_mem (O : Subring F) {r : F} (hr : r ≠ 0)
    {σ : Equiv.Perm (Coord m)} {c : Coord m → Fˣ} (h : IsPlaneSigned σ c) (x y : Coord m) :
    ((((wingBasis m r hr)⁻¹ * monomial σ c * wingBasis m r hr : GeneralLinear _ F)) :
      Matrix (Coord m) (Coord m) F) x y ∈ O := by
  rw [Units.val_mul, Units.val_mul, wingConj_apply]
  obtain ⟨z, hz | hz⟩ := wingConj_monomial_eq hr h (Pi.single y 1) x <;> rw [hz]
  · by_cases e : z = y
    · subst e
      rw [Pi.single_eq_same]
      exact O.one_mem
    · rw [Pi.single_eq_of_ne e]
      exact O.zero_mem
  · by_cases e : z = y
    · subst e
      rw [Pi.single_eq_same]
      exact O.neg_mem O.one_mem
    · rw [Pi.single_eq_of_ne e, neg_zero]
      exact O.zero_mem

/-- The wing conjugate of a signed permutation fixing the binary plane is integral over every
subring. -/
theorem wingConj_monomial_mem (O : Subring F) {r : F} (hr : r ≠ 0)
    {σ : Equiv.Perm (Coord m)} {c : Coord m → Fˣ} (h : IsPlaneSigned σ c) :
    (wingBasis m r hr)⁻¹ * monomial σ c * wingBasis m r hr ∈
      GeneralLinearGroup.integralSubgroup (Coord m) O := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨wingConj_monomial_apply_mem O hr h, ?_⟩
  have e : ((wingBasis m r hr)⁻¹ * monomial σ c * wingBasis m r hr)⁻¹ =
      (wingBasis m r hr)⁻¹ * monomial σ.symm (fun y => (c (σ.symm y))⁻¹) *
        wingBasis m r hr := by
    rw [← monomial_inv_eq]
    group
  rw [e]
  exact wingConj_monomial_apply_mem O hr h.symm

end Plane

open scoped PadicPoints

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- The compact model of a flag `s` of split discriminant: the stabilizer of the lattice of the
wing of `s`, and of the lattice of the chosen wing `r` when `s` has no wing. -/
def wingModel (s : StandardFlag m d) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    Subgroup (points m d) :=
  integralModel F (⟨s.cuts, some (s.wing.getD r)⟩ : StandardFlag m d)

theorem isOpen_wingModel (s : StandardFlag m d) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    IsOpen (wingModel F s r : Set (points m d)) :=
  isOpen_integralModel F _

theorem isCompact_wingModel (s : StandardFlag m d) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    IsCompact (wingModel F s r : Set (points m d)) :=
  isCompact_integralModel F _

/-- The long representative of every flag lies in its compact model of split discriminant. -/
theorem long_mem_wingModel (s : StandardFlag m d) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    (jacquetCell F s).long ∈ wingModel F s r := by
  rcases s with ⟨c, _ | r'⟩
  · rw [wingModel, integralModel, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup]
    change (basis (⟨c, some r⟩ : StandardFlag m d))⁻¹ * long (⟨c, none⟩ : StandardFlag m d) *
      basis (⟨c, some r⟩ : StandardFlag m d) ∈ _
    have hl : long (⟨c, none⟩ : StandardFlag m d) = longMatrix F.Carrier c.widen := by
      simp [long, basis, turn, cells]
    rw [hl]
    exact wingConj_monomial_mem _ (wing_ne_zero r) (isPlaneSigned_longMatrix_widen c)
  · show (jacquetCell F ⟨c, some r'⟩).long ∈ integralModel F ⟨c, some r'⟩
    exact long_mem_integralModel F _

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
