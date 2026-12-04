import Langlands.Group.GL.InversionRoots
import Langlands.AllField.Group.GL.UnipotentPatternHaar
import Langlands.Group.GL.PermutationConjugateUnipotent
import Langlands.Group.GL.IntegralSubgroup

/-! # Coordinates and product measures on the groups `U ∩ w U⁻ w⁻¹` -/

noncomputable section

open MeasureTheory

namespace Langlands.GeneralLinear

universe u

variable {F : Type u} [Field F] {r : ℕ}

private theorem perm_apply_inv (w : Equiv.Perm (Fin r)) (x : Fin r) : w (w⁻¹ x) = x :=
  w.apply_symm_apply x

private theorem perm_inv_apply (w : Equiv.Perm (Fin r)) (x : Fin r) : w⁻¹ (w x) = x :=
  w.symm_apply_apply x

/-- The roots `(i, j)` of `U ∩ w U⁻ w⁻¹`, indexing its matrix coordinates. -/
abbrev InversionRoot (w : Equiv.Perm (Fin r)) := {ij : Fin r × Fin r // IsInversionRoot w ij}

variable (F) in
/-- The group `U ∩ w U⁻ w⁻¹`, for the permutation matrix of `w` sending `e j` to `e (w j)`. -/
abbrev inversionUnipotent (w : Equiv.Perm (Fin r)) : Subgroup (GeneralLinear r F) :=
  permutationUnipotentMinus r F w⁻¹

theorem mem_inversionUnipotent_iff {w : Equiv.Perm (Fin r)} {g : GeneralLinear r F} :
    g ∈ inversionUnipotent F w ↔
      g ∈ upperUnipotent r F ∧ ∀ i j : Fin r, w⁻¹ i < w⁻¹ j → g i j = 0 :=
  mem_permutationUnipotentMinus_iff_entries r F w⁻¹ g

theorem inversionUnipotent_le_upperUnipotent (w : Equiv.Perm (Fin r)) :
    inversionUnipotent F w ≤ upperUnipotent r F :=
  inf_le_left

private theorem inv_lt_of_not_isInversionRoot {w : Equiv.Perm (Fin r)} {i j : Fin r} (hij : i < j)
    (h : ¬IsInversionRoot w (i, j)) : w⁻¹ i < w⁻¹ j := by
  rcases lt_or_gt_of_ne ((w⁻¹).injective.ne hij.ne) with h1 | h1
  · exact h1
  · exact absurd ⟨hij, h1⟩ h

/-- The zero pattern of `U ∩ w U⁻ w⁻¹` inside the upper unipotent group. -/
theorem mem_inversionUnipotent_iff_pattern (w : Equiv.Perm (Fin r)) (g : upperUnipotent r F) :
    g.val ∈ inversionUnipotent F w ↔
      ∀ ij : UpperEntryPair r, ¬IsInversionRoot w ij.val → g.val ij.val.1 ij.val.2 = 0 := by
  rw [mem_inversionUnipotent_iff]
  constructor
  · rintro ⟨-, h⟩ ij hij
    exact h _ _ (inv_lt_of_not_isInversionRoot ij.2 hij)
  · intro h
    refine ⟨g.2, fun i j hij => ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h ⟨(i, j), hlt⟩ (fun hr => lt_asymm hr.2 hij)
    · exact absurd hij (lt_irrefl _)
    · exact g.2.1 hgt

/-- Entries of `U ∩ w U⁻ w⁻¹` vanish off the diagonal and the inversion roots. -/
theorem inversionUnipotent_entry_eq {w : Equiv.Perm (Fin r)} {g : GeneralLinear r F}
    (hg : g ∈ inversionUnipotent F w) {i j : Fin r} (h : ¬IsInversionRoot w (i, j)) :
    g i j = if i = j then 1 else 0 := by
  rw [mem_inversionUnipotent_iff] at hg
  split_ifs with hij
  · subst hij
    exact hg.1.2 i
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hg.2 i j (inv_lt_of_not_isInversionRoot hlt h)
    · exact absurd heq hij
    · exact hg.1.1 hgt

section Coordinates

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The coordinates of `U ∩ w U⁻ w⁻¹`: its entries at the inversion roots. -/
def inversionCoordinates (w : Equiv.Perm (Fin r)) :
    inversionUnipotent F w ≃ₜ (InversionRoot w → F) :=
  patternCoordinates (inversionUnipotent_le_upperUnipotent w) (IsInversionRoot w)
    (fun _ h => h.1) (mem_inversionUnipotent_iff_pattern w)

@[simp]
theorem inversionCoordinates_apply (w : Equiv.Perm (Fin r)) (g : inversionUnipotent F w)
    (ij : InversionRoot w) :
    inversionCoordinates w g ij = g.val ij.val.1 ij.val.2 :=
  rfl

/-- The matrix with prescribed inversion-root entries. -/
theorem inversionCoordinates_symm_entry (w : Equiv.Perm (Fin r)) (X : InversionRoot w → F)
    (i j : Fin r) :
    ((inversionCoordinates w).symm X).val i j =
      if h : IsInversionRoot w (i, j) then X ⟨(i, j), h⟩ else if i = j then 1 else 0 := by
  split_ifs with h hij
  · exact congrFun ((inversionCoordinates w).apply_symm_apply X) ⟨(i, j), h⟩
  · rw [inversionUnipotent_entry_eq ((inversionCoordinates w).symm X).2 h, ite_eq_left hij]
  · rw [inversionUnipotent_entry_eq ((inversionCoordinates w).symm X).2 h, ite_eq_right hij]

/-- Extension of inversion-root entries by zero to all strictly upper positions. -/
def inversionRootExtension (w : Equiv.Perm (Fin r)) (X : InversionRoot w → F)
    (kl : UpperEntryPair r) : F :=
  if h : IsInversionRoot w kl.val then X ⟨kl.val, h⟩ else 0

theorem upperEntryCoordinates_inversionCoordinates_symm (w : Equiv.Perm (Fin r))
    (X : InversionRoot w → F) (kl : UpperEntryPair r) :
    upperEntryCoordinates r ⟨((inversionCoordinates w).symm X).val,
        inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).2⟩ kl =
      inversionRootExtension w X kl := by
  rw [upperEntryCoordinates_apply]
  change ((inversionCoordinates w).symm X).val kl.val.1 kl.val.2 = _
  rw [inversionCoordinates_symm_entry, inversionRootExtension]
  split_ifs with h h'
  · rfl
  · exact absurd h' kl.2.ne
  · rfl

/-- The gap `j - i` of a root, along which left translation is triangular. -/
def inversionRootGap {w : Equiv.Perm (Fin r)} (ij : InversionRoot w) : ℕ :=
  ij.val.2.val - ij.val.1.val

/-- After subtracting the identity, a left translation in inversion coordinates depends at a
root only on the coordinates of strictly smaller gap. -/
theorem inversionCoordinates_mul_sub_depends {w : Equiv.Perm (Fin r)} (a : inversionUnipotent F w)
    (ij : InversionRoot w) (X Y : InversionRoot w → F)
    (heq : ∀ kl : InversionRoot w, inversionRootGap kl < inversionRootGap ij → X kl = Y kl) :
    inversionCoordinates w (a * (inversionCoordinates w).symm X) ij - X ij =
      inversionCoordinates w (a * (inversionCoordinates w).symm Y) ij - Y ij := by
  let e := inversionCoordinates (F := F) w
  let hU := inversionUnipotent_le_upperUnipotent (F := F) w
  let ι : inversionUnipotent F w → upperUnipotent r F := fun b => ⟨b.val, hU b.2⟩
  let j : UpperEntryPair r := ⟨ij.val, ij.2.1⟩
  have hentry (b : inversionUnipotent F w) : e b ij = upperEntryCoordinates r (ι b) j :=
    (upperEntryCoordinates_apply (ι b) j).symm
  have hmul (b c : inversionUnipotent F w) : ι (b * c) = ι b * ι c := rfl
  have hX : X ij = upperEntryCoordinates r (ι (e.symm X)) j := by
    rw [← hentry, Homeomorph.apply_symm_apply]
  have hY : Y ij = upperEntryCoordinates r (ι (e.symm Y)) j := by
    rw [← hentry, Homeomorph.apply_symm_apply]
  change e (a * e.symm X) ij - X ij = e (a * e.symm Y) ij - Y ij
  rw [hentry, hentry, hmul, hmul, upperEntryCoordinates_mul, upperEntryCoordinates_mul, hX, hY]
  have hsum :
      (∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (ι a) ⟨(j.val.1, k), k.2.1⟩ *
          upperEntryCoordinates r (ι (e.symm X)) ⟨(k, j.val.2), k.2.2⟩) =
      ∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (ι a) ⟨(j.val.1, k), k.2.1⟩ *
          upperEntryCoordinates r (ι (e.symm Y)) ⟨(k, j.val.2), k.2.2⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    rw [upperEntryCoordinates_inversionCoordinates_symm, upperEntryCoordinates_inversionCoordinates_symm,
      inversionRootExtension, inversionRootExtension]
    split_ifs with hk
    · apply heq
      have ha : ij.val.1.val < k.val.val := k.2.1
      have hb : k.val.val < ij.val.2.val := k.2.2
      show ij.val.2.val - k.val.val < ij.val.2.val - ij.val.1.val
      omega
    · rfl
  rw [hsum]
  abel

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Left translation in inversion coordinates preserves every product of translation-invariant
sigma-finite measures. -/
theorem inversionCoordinates_mul_measurePreserving (μF : Measure F) [SigmaFinite μF]
    [μF.IsAddLeftInvariant] {w : Equiv.Perm (Fin r)} (a : inversionUnipotent F w) :
    MeasurePreserving (fun X => inversionCoordinates w (a * (inversionCoordinates w).symm X))
      (Measure.pi fun _ => μF) (Measure.pi fun _ => μF) := by
  let e := inversionCoordinates (F := F) w
  let f : (InversionRoot w → F) → InversionRoot w → F := fun X => e (a * e.symm X) - X
  have hf : Continuous f :=
    (e.continuous.comp (continuous_const.mul e.symm.continuous)).sub continuous_id
  have hp := HarmonicAnalysis.finiteTriangularTranslation (InversionRoot w) (fun _ => F)
    (fun _ => μF) inversionRootGap f hf.measurable
    (fun ij X Y h => inversionCoordinates_mul_sub_depends a ij X Y h)
  have he : (fun X ij => f X ij + X ij) = fun X => e (a * e.symm X) := by
    funext X ij
    exact sub_add_cancel _ _
  rw [he] at hp
  exact hp

end Coordinates

/-! ### Length-additive products -/

section Product

variable {w₁ w₂ : Equiv.Perm (Fin r)}
  (h : permutationInversionCount r (w₁ * w₂) =
    permutationInversionCount r w₁ + permutationInversionCount r w₂)

include h in
/-- For a length-additive product, `w₁ (U ∩ w₂ U⁻ w₂⁻¹) w₁⁻¹ ⊆ U ∩ w₁w₂ U⁻ (w₁w₂)⁻¹`. -/
theorem permutation_conj_mem_inversionUnipotent_mul {a : GeneralLinear r F}
    (ha : a ∈ inversionUnipotent F w₂) :
    permutation r F w₁ * a * (permutation r F w₁)⁻¹ ∈ inversionUnipotent F (w₁ * w₂) := by
  have ha' := mem_inversionUnipotent_iff.mp ha
  rw [mem_inversionUnipotent_iff]
  refine ⟨⟨fun i j hji => ?_, fun i => ?_⟩, fun i j hij => ?_⟩
  · change (permutation r F w₁ * a * (permutation r F w₁)⁻¹) i j = 0
    rw [permutation_conjugate_entry]
    rcases lt_trichotomy (w₁⁻¹ i) (w₁⁻¹ j) with hlt | heq | hgt
    · by_cases hr : IsInversionRoot w₂ (w₁⁻¹ i, w₁⁻¹ j)
      · have := lt_of_isInversionRoot_of_add h hr
        rw [perm_apply_inv, perm_apply_inv] at this
        exact absurd this (lt_asymm hji)
      · rw [inversionUnipotent_entry_eq ha hr, ite_eq_right hlt.ne]
    · exact absurd ((w₁⁻¹).injective heq) hji.ne'
    · exact ha'.1.1 hgt
  · change (permutation r F w₁ * a * (permutation r F w₁)⁻¹) i i = 1
    rw [permutation_conjugate_entry]
    exact ha'.1.2 _
  · rw [permutation_conjugate_entry]
    apply ha'.2
    simpa [mul_inv_rev] using hij

include h in
/-- For a length-additive product, `U ∩ w₁ U⁻ w₁⁻¹ ⊆ U ∩ w₁w₂ U⁻ (w₁w₂)⁻¹`. -/
theorem inversionUnipotent_le_mul : inversionUnipotent F w₁ ≤ inversionUnipotent F (w₁ * w₂) := by
  intro g hg
  have hg' := mem_inversionUnipotent_iff.mp hg
  refine mem_inversionUnipotent_iff.mpr ⟨hg'.1, fun i j hij => ?_⟩
  by_cases hr : IsInversionRoot w₁ (i, j)
  · have h₁₂ := (isInversionRoot_mul_iff h i j).mpr (Or.inl hr)
    exact absurd hij (lt_asymm h₁₂.2)
  · rw [inversionUnipotent_entry_eq hg hr, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hij

/-- The product `(a₂, a₁) ↦ w₁ a₂ w₁⁻¹ a₁` into `U ∩ w₁w₂ U⁻ (w₁w₂)⁻¹`. -/
def inversionProduct (a₂ : inversionUnipotent F w₂) (a₁ : inversionUnipotent F w₁) :
    inversionUnipotent F (w₁ * w₂) :=
  ⟨permutation r F w₁ * a₂.val * (permutation r F w₁)⁻¹ * a₁.val,
    mul_mem (permutation_conj_mem_inversionUnipotent_mul h a₂.2)
      (inversionUnipotent_le_mul h a₁.2)⟩

@[simp]
theorem inversionProduct_val (a₂ : inversionUnipotent F w₂) (a₁ : inversionUnipotent F w₁) :
    (inversionProduct h a₂ a₁).val =
      permutation r F w₁ * a₂.val * (permutation r F w₁)⁻¹ * a₁.val :=
  rfl

private theorem not_isInversionRoot_of_translate {k l : Fin r} (hkl : IsInversionRoot w₂ (k, l)) :
    ¬IsInversionRoot w₁ (w₁ k, w₁ l) := by
  rintro ⟨-, h₂⟩
  change w₁⁻¹ (w₁ l) < w₁⁻¹ (w₁ k) at h₂
  rw [perm_inv_apply, perm_inv_apply] at h₂
  exact lt_asymm hkl.1 h₂

/-- The roots of a length-additive product split into the `w₁`-translates of the roots of
`w₂` and the roots of `w₁`. -/
def inversionRootSumEquiv : InversionRoot (w₁ * w₂) ≃ InversionRoot w₂ ⊕ InversionRoot w₁ where
  toFun c := if h₁ : IsInversionRoot w₁ c.val then Sum.inr ⟨c.val, h₁⟩
    else Sum.inl ⟨(w₁⁻¹ c.val.1, w₁⁻¹ c.val.2),
      ((isInversionRoot_mul_iff h c.val.1 c.val.2).mp c.2).resolve_left h₁⟩
  invFun := Sum.elim
    (fun d => ⟨(w₁ d.val.1, w₁ d.val.2), (isInversionRoot_mul_iff h _ _).mpr
      (Or.inr (by rw [perm_inv_apply, perm_inv_apply]; exact d.2))⟩)
    (fun d => ⟨d.val, (isInversionRoot_mul_iff h d.val.1 d.val.2).mpr (Or.inl d.2)⟩)
  left_inv c := by
    by_cases h₁ : IsInversionRoot w₁ c.val
    · simp only [dite_eq_left h₁, Sum.elim_inr]
    · simp only [dite_eq_right h₁, Sum.elim_inl]
      exact Subtype.ext (Prod.ext (perm_apply_inv w₁ c.val.1) (perm_apply_inv w₁ c.val.2))
  right_inv d := by
    rcases d with d | d
    · exact (dite_eq_right (not_isInversionRoot_of_translate (w₁ := w₁) d.2)).trans
        (congrArg Sum.inl
          (Subtype.ext (Prod.ext (perm_inv_apply w₁ d.val.1) (perm_inv_apply w₁ d.val.2))))
    · exact dite_eq_left d.2

theorem inversionRootSumEquiv_symm_inl (d : InversionRoot w₂) :
    ((inversionRootSumEquiv h).symm (Sum.inl d)).val = (w₁ d.val.1, w₁ d.val.2) :=
  rfl

theorem inversionRootSumEquiv_symm_inr (d : InversionRoot w₁) :
    ((inversionRootSumEquiv h).symm (Sum.inr d)).val = d.val :=
  rfl

/-- Assemble coordinates of `U ∩ w₁w₂ U⁻ (w₁w₂)⁻¹` from those of the two factors. -/
def inversionRootAssemble (X : (InversionRoot w₂ → F) × (InversionRoot w₁ → F)) :
    InversionRoot (w₁ * w₂) → F :=
  fun c => Sum.elim X.1 X.2 (inversionRootSumEquiv h c)

section Measure

variable [MeasurableSpace F]

omit [Field F] in
theorem measurePreserving_inversionRootAssemble (μF : Measure F) [SigmaFinite μF] :
    MeasurePreserving (inversionRootAssemble (F := F) h)
      ((Measure.pi fun _ : InversionRoot w₂ => μF).prod (Measure.pi fun _ : InversionRoot w₁ => μF))
      (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) := by
  let e := inversionRootSumEquiv h
  have h₁ := measurePreserving_sumPiEquivProdPi_symm (fun _ : InversionRoot w₂ ⊕ InversionRoot w₁ => μF)
  have h₂ := measurePreserving_piCongrLeft (fun _ : InversionRoot (w₁ * w₂) => μF) e.symm
  have hcomp := h₂.comp h₁
  convert hcomp using 1
  funext X c
  obtain ⟨d, rfl⟩ := e.symm.surjective c
  change Sum.elim X.1 X.2 (e (e.symm d)) = _
  rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    Equiv.apply_symm_apply]
  rcases d with d | d <;> rfl

end Measure

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- Coordinates of `U ∩ w₂ U⁻ w₂⁻¹` read off from coordinates of the product group. -/
def inversionRootLeft (Y : InversionRoot (w₁ * w₂) → F) : InversionRoot w₂ → F :=
  fun d => Y ((inversionRootSumEquiv h).symm (Sum.inl d))

/-- Coordinates of `U ∩ w₁ U⁻ w₁⁻¹` read off from coordinates of the product group. -/
def inversionRootRight (Y : InversionRoot (w₁ * w₂) → F) : InversionRoot w₁ → F :=
  fun d => Y ((inversionRootSumEquiv h).symm (Sum.inr d))

/-- The product map in coordinates, as a self-map of the coordinates of the product group. -/
def inversionProductShear (Y : InversionRoot (w₁ * w₂) → F) : InversionRoot (w₁ * w₂) → F :=
  inversionCoordinates (w₁ * w₂) (inversionProduct h
    ((inversionCoordinates w₂).symm (inversionRootLeft h Y))
    ((inversionCoordinates w₁).symm (inversionRootRight h Y)))

private def leftEntry (Y : InversionRoot (w₁ * w₂) → F) (kl : UpperEntryPair r) : F :=
  if hk : IsInversionRoot w₂ (w₁⁻¹ kl.val.1, w₁⁻¹ kl.val.2) then
    Y ⟨kl.val, (isInversionRoot_mul_iff h kl.val.1 kl.val.2).mpr (Or.inr hk)⟩ else 0

private def rightEntry (Y : InversionRoot (w₁ * w₂) → F) (kl : UpperEntryPair r) : F :=
  if hk : IsInversionRoot w₁ kl.val then
    Y ⟨kl.val, (isInversionRoot_mul_iff h kl.val.1 kl.val.2).mpr (Or.inl hk)⟩ else 0

private theorem conj_entry (Y : InversionRoot (w₁ * w₂) → F) (kl : UpperEntryPair r) :
    (permutation r F w₁ * ((inversionCoordinates w₂).symm (inversionRootLeft h Y)).val *
      (permutation r F w₁)⁻¹) kl.val.1 kl.val.2 = leftEntry h Y kl := by
  rw [permutation_conjugate_entry, inversionCoordinates_symm_entry, leftEntry]
  split_ifs with hk hkl
  · apply congrArg Y
    apply Subtype.ext
    rw [inversionRootSumEquiv_symm_inl, perm_apply_inv, perm_apply_inv]
  · exact absurd ((w₁⁻¹).injective hkl) kl.2.ne
  · rfl

private theorem right_entry (Y : InversionRoot (w₁ * w₂) → F) (kl : UpperEntryPair r) :
    ((inversionCoordinates w₁).symm (inversionRootRight h Y)).val kl.val.1 kl.val.2 =
      rightEntry h Y kl := by
  rw [inversionCoordinates_symm_entry, rightEntry]
  split_ifs with hk hkl
  · rfl
  · exact absurd hkl kl.2.ne
  · rfl

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem leftEntry_add_rightEntry (Y : InversionRoot (w₁ * w₂) → F)
    (c : InversionRoot (w₁ * w₂)) :
    leftEntry h Y ⟨c.val, c.2.1⟩ + rightEntry h Y ⟨c.val, c.2.1⟩ = Y c := by
  simp only [leftEntry, rightEntry]
  by_cases h₁ : IsInversionRoot w₁ c.val
  · have h₂ : ¬IsInversionRoot w₂ (w₁⁻¹ c.val.1, w₁⁻¹ c.val.2) := fun h₂ => by
      have := not_isInversionRoot_of_translate (w₁ := w₁) h₂
      rw [perm_apply_inv, perm_apply_inv] at this
      exact this h₁
    rw [dite_eq_right h₂, dite_eq_left h₁, zero_add]
  · have h₂ := ((isInversionRoot_mul_iff h c.val.1 c.val.2).mp c.2).resolve_left h₁
    rw [dite_eq_left h₂, dite_eq_right h₁, add_zero]

/-- The product map in coordinates is a triangular shear: after subtracting the identity, its
coordinate at a root depends only on coordinates of strictly smaller gap. -/
theorem inversionProductShear_sub_depends (c : InversionRoot (w₁ * w₂))
    (Y Z : InversionRoot (w₁ * w₂) → F)
    (heq : ∀ d : InversionRoot (w₁ * w₂), inversionRootGap d < inversionRootGap c → Y d = Z d) :
    inversionProductShear h Y c - Y c = inversionProductShear h Z c - Z c := by
  let hU (w : Equiv.Perm (Fin r)) := inversionUnipotent_le_upperUnipotent (F := F) w
  let j : UpperEntryPair r := ⟨c.val, c.2.1⟩
  have hform (V : InversionRoot (w₁ * w₂) → F) :
      inversionProductShear h V c = leftEntry h V j + rightEntry h V j +
        ∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
          leftEntry h V ⟨(j.val.1, k), k.2.1⟩ * rightEntry h V ⟨(k, j.val.2), k.2.2⟩ := by
    let A : upperUnipotent r F := ⟨_, hU _ (permutation_conj_mem_inversionUnipotent_mul h
      ((inversionCoordinates w₂).symm (inversionRootLeft h V)).2)⟩
    let B : upperUnipotent r F := ⟨_, hU _ ((inversionCoordinates w₁).symm (inversionRootRight h V)).2⟩
    have hA (kl : UpperEntryPair r) : upperEntryCoordinates r A kl = leftEntry h V kl := by
      rw [upperEntryCoordinates_apply]
      exact conj_entry h V kl
    have hB (kl : UpperEntryPair r) : upperEntryCoordinates r B kl = rightEntry h V kl := by
      rw [upperEntryCoordinates_apply]
      exact right_entry h V kl
    have hc : inversionProductShear h V c = upperEntryCoordinates r (A * B) j := by
      rw [upperEntryCoordinates_apply]
      rfl
    rw [hc, upperEntryCoordinates_mul, hA, hB]
    simp only [hA, hB]
  rw [hform, hform, leftEntry_add_rightEntry, leftEntry_add_rightEntry]
  have hsum :
      (∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
          leftEntry h Y ⟨(j.val.1, k), k.2.1⟩ * rightEntry h Y ⟨(k, j.val.2), k.2.2⟩) =
        ∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
          leftEntry h Z ⟨(j.val.1, k), k.2.1⟩ * rightEntry h Z ⟨(k, j.val.2), k.2.2⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    have ha : c.val.1.val < k.val.val := k.2.1
    have hb : k.val.val < c.val.2.val := k.2.2
    congr 1
    · simp only [leftEntry]
      split_ifs with hk
      · apply heq
        show k.val.val - c.val.1.val < c.val.2.val - c.val.1.val
        omega
      · rfl
    · simp only [rightEntry]
      split_ifs with hk
      · apply heq
        show c.val.2.val - k.val.val < c.val.2.val - c.val.1.val
        omega
      · rfl
  rw [hsum]
  abel

theorem continuous_inversionProductShear : Continuous (inversionProductShear (F := F) h) := by
  unfold inversionProductShear
  refine (inversionCoordinates (w₁ * w₂)).continuous.comp ?_
  apply Continuous.subtype_mk
  have hl : Continuous (inversionRootLeft (F := F) h) :=
    continuous_pi fun d => continuous_apply _
  have hr : Continuous (inversionRootRight (F := F) h) :=
    continuous_pi fun d => continuous_apply _
  exact ((continuous_const.mul (continuous_subtype_val.comp
    ((inversionCoordinates w₂).symm.continuous.comp hl))).mul continuous_const).mul
    (continuous_subtype_val.comp ((inversionCoordinates w₁).symm.continuous.comp hr))

theorem inversionProductShear_assemble (X : (InversionRoot w₂ → F) × (InversionRoot w₁ → F)) :
    inversionProductShear h (inversionRootAssemble h X) =
      inversionCoordinates (w₁ * w₂) (inversionProduct h
        ((inversionCoordinates w₂).symm X.1) ((inversionCoordinates w₁).symm X.2)) := by
  have hl : inversionRootLeft h (inversionRootAssemble h X) = X.1 := by
    funext d
    simp only [inversionRootLeft, inversionRootAssemble, Equiv.apply_symm_apply, Sum.elim_inl]
  have hr : inversionRootRight h (inversionRootAssemble h X) = X.2 := by
    funext d
    simp only [inversionRootRight, inversionRootAssemble, Equiv.apply_symm_apply, Sum.elim_inr]
  rw [inversionProductShear, hl, hr]

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The product map `(a₂, a₁) ↦ w₁ a₂ w₁⁻¹ a₁` of a length-additive product, in inversion
coordinates, carries the product of the coordinate measures to the coordinate measure. -/
theorem inversionProduct_measurePreserving (μF : Measure F) [SigmaFinite μF]
    [μF.IsAddLeftInvariant] :
    MeasurePreserving
      (fun X : (InversionRoot w₂ → F) × (InversionRoot w₁ → F) =>
        inversionCoordinates (w₁ * w₂) (inversionProduct h
          ((inversionCoordinates w₂).symm X.1) ((inversionCoordinates w₁).symm X.2)))
      ((Measure.pi fun _ : InversionRoot w₂ => μF).prod (Measure.pi fun _ : InversionRoot w₁ => μF))
      (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μF) := by
  let f : (InversionRoot (w₁ * w₂) → F) → InversionRoot (w₁ * w₂) → F :=
    fun Y => inversionProductShear h Y - Y
  have hf : Continuous f := (continuous_inversionProductShear h).sub continuous_id
  have hp := HarmonicAnalysis.finiteTriangularTranslation (InversionRoot (w₁ * w₂)) (fun _ => F)
    (fun _ => μF) inversionRootGap f hf.measurable
    (fun c Y Z hYZ => inversionProductShear_sub_depends h c Y Z hYZ)
  have he : (fun Y c => f Y c + Y c) = inversionProductShear h := by
    funext Y c
    exact sub_add_cancel _ _
  rw [he] at hp
  have hcomp := hp.comp (measurePreserving_inversionRootAssemble h μF)
  convert hcomp using 1
  funext X
  exact (inversionProductShear_assemble h X).symm

end Product

/-! ### Integral points -/

section Integral

/-- An upper unipotent matrix with entries in a subring has inverse with entries in it. -/
theorem upperUnipotent_inv_entry_mem (O : Subring F) {g : GeneralLinear r F}
    (hg : g ∈ upperUnipotent r F) (hO : ∀ i j, g i j ∈ O) (i j : Fin r) : g⁻¹ i j ∈ O := by
  let A : Matrix (Fin r) (Fin r) O := fun a b => ⟨g a b, hO a b⟩
  have hA : A.map O.subtype = (g : Matrix (Fin r) (Fin r) F) := rfl
  have hdet : (g : Matrix (Fin r) (Fin r) F).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hg.1]
    exact Finset.prod_eq_one fun a _ => hg.2 a
  have hinv : ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      (g : Matrix (Fin r) (Fin r) F).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have hadj : (g : Matrix (Fin r) (Fin r) F).adjugate = A.adjugate.map O.subtype := by
    rw [← hA]
    exact (RingHom.map_adjugate O.subtype A).symm
  change ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i j ∈ O
  rw [hinv, hadj]
  exact (A.adjugate i j).2

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- A point of `U ∩ w U⁻ w⁻¹` is integral exactly when its inversion coordinates are. -/
theorem inversionCoordinates_symm_mem_integralSubgroup_iff (O : Subring F)
    (w : Equiv.Perm (Fin r)) (X : InversionRoot w → F) :
    ((inversionCoordinates w).symm X).val ∈ GeneralLinearGroup.integralSubgroup (Fin r) O ↔
      ∀ c, X c ∈ O := by
  let g := ((inversionCoordinates w).symm X).val
  have hg : g ∈ upperUnipotent r F :=
    inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).2
  rw [GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · rintro ⟨h, -⟩ c
    have := h c.val.1 c.val.2
    rwa [inversionCoordinates_symm_entry, dite_eq_left c.2] at this
  · intro hX
    have hent : ∀ i j, g i j ∈ O := by
      intro i j
      change ((inversionCoordinates w).symm X).val i j ∈ O
      rw [inversionCoordinates_symm_entry]
      split_ifs
      · exact hX _
      · exact O.one_mem
      · exact O.zero_mem
    exact ⟨hent, upperUnipotent_inv_entry_mem O hg hent⟩

end Integral

end Langlands.GeneralLinear
