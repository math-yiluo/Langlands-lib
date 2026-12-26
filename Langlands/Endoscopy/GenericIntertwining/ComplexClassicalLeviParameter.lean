import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.Endoscopy.Classical.SplitBCLeviProof

/-! # Parameters through standard Levi subgroups of the complex classical groups

For a set of cuts `c` of `n`, the standard Levi subgroup of `Sp_{2n}` or `SO_{2n+1}` is
`∏_{k ∈ c.ends} GL_{width k} × G_{n - c.last}`, and the same holds for the dual group. The
diagonal parameter of a torus character `χ` is the image, under the block embedding of the dual
Levi, of the diagonal parameters of the restrictions of `χ` to the blocks and to the residual
coordinates. When `χ = dataCharacter d` is unitary, assembling blockwise conjugate
parameters in `dualFamily b` gives a parameter of the principal series `bcPrincipalSeries b d`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe u w

/-! ### Coordinates of the blocks -/

section Coordinates

variable {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- The torus coordinate `c.start k + i` of the `i`-th coordinate of the block of `k`. -/
def blockCoord (k : c.ends) (i : Fin (c.width k)) : Fin n :=
  ⟨c.start k + i, (blockPos_lt_last (b := .sp) c k i).trans_le (last_le c)⟩

/-- The torus coordinate `c.last + j` of the `j`-th residual coordinate. -/
def residualCoord (j : Fin (n - c.last)) : Fin n :=
  ⟨c.last + j, by have := j.2; have := last_le c; omega⟩

theorem blockPos_eq_row (b : Family) (k : c.ends) (i : Fin (c.width k)) :
    blockPos b c k i = row b (blockCoord c k i) := rfl

theorem middlePos_row (b : Family) (j : Fin (n - c.last)) :
    middlePos b c (row b j) = row b (residualCoord c j) := rfl

theorem middlePos_rev_row (b : Family) (j : Fin (n - c.last)) :
    middlePos b c (row b j).rev = (row b (residualCoord c j)).rev := by
  have hl := last_le c
  have hs := size_eq b hl
  have hj := j.2
  have h2 := two_mul_le_size b (n - c.last)
  apply Fin.ext
  rw [middlePos_val, Fin.val_rev, Fin.val_rev]
  simp only [row, residualCoord]
  omega

variable {F : Type u} [Field F]

theorem weight_blockPos (b : Family) (t : Fin n → Fˣ) (k : c.ends) (i : Fin (c.width k)) :
    weight b (blockPos b c k i) t = t (blockCoord c k i) := by
  rw [blockPos_eq_row, weight_row_eq]

theorem weight_rev_blockPos (b : Family) (t : Fin n → Fˣ) (k : c.ends) (i : Fin (c.width k)) :
    weight b (blockPos b c k i).rev t = (t (blockCoord c k i))⁻¹ := by
  rw [blockPos_eq_row, weight_rev_row]

theorem weight_middlePos (b : Family) (t : Fin n → Fˣ) (x : Index b (n - c.last)) :
    weight b (middlePos b c x) t = weight b x fun j => t (residualCoord c j) := by
  rcases coord_cases b x with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨h, h'⟩
  · rw [middlePos_row, weight_row_eq, weight_row_eq]
  · rw [middlePos_rev_row, weight_rev_row, weight_rev_row]
  · have hl := last_le c
    have hs := size_eq b hl
    rw [weight_middle b _ h h']
    apply weight_middle
    · rw [middlePos_val]
      omega
    · rw [Fin.val_rev, middlePos_val]
      rw [Fin.val_rev] at h'
      omega

end Coordinates

/-! ### Diagonal matrices of the general linear blocks -/

section GLBlocks

variable {F : Type u} [Field F] (w : ℕ)

/-- The diagonal torus of `GL_w`. -/
def glDiagonal : (Fin w → Fˣ) →* Matrix.GeneralLinearGroup (Fin w) F :=
  Langlands.GeneralLinear.Iwasawa.diagonalUnits (F := F) (m := w)

theorem coe_glDiagonal (t : Fin w → Fˣ) :
    (glDiagonal w t : Matrix (Fin w) (Fin w) F) = Matrix.diagonal fun j => (t j : F) := rfl

variable {w}

/-- The diagonal Weil homomorphism for any tuple of continuous characters of `ℂˣ`.
Knapp's correspondence pairs this sum with the irreducible quotient of the ordered
principal series. For unitary inducing data the principal series itself is irreducible. -/
def glParameter (χ : TorusCharacter w) : ComplexWeil →* Matrix.GeneralLinearGroup (Fin w) ℂ :=
  (glDiagonal w).comp (torusValue χ)

theorem coe_glParameter (χ : TorusCharacter w) (z : ComplexWeil) :
    (glParameter χ z : Matrix (Fin w) (Fin w) ℂ) = Matrix.diagonal fun j => ((χ j z : ℂˣ) : ℂ) :=
  rfl

end GLBlocks

/-! ### Restriction and assembly of torus characters -/

section Characters

variable {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- The restriction of a torus character to the block of `k`. -/
def blockCharacter (χ : TorusCharacter n) (k : c.ends) : TorusCharacter (c.width k) :=
  fun i => χ (blockCoord c k i)

/-- The restriction of a torus character to the residual coordinates. -/
def residualCharacter (χ : TorusCharacter n) : TorusCharacter (n - c.last) :=
  fun j => χ (residualCoord c j)

theorem IsUnitary.blockCharacter {χ : TorusCharacter n} (hχ : IsUnitary χ) (k : c.ends) :
    IsUnitary (ComplexClassical.blockCharacter c χ k) :=
  fun _ z => hχ _ z

theorem IsUnitary.residualCharacter {χ : TorusCharacter n} (hχ : IsUnitary χ) :
    IsUnitary (ComplexClassical.residualCharacter c χ) :=
  fun _ z => hχ _ z

/-- The block and position of a coordinate before `c.last`. -/
def cellOf (x : Fin n) (hx : (x : ℕ) < c.last) : Cell c :=
  let h := exists_blockPos (b := .sp) c (x := row .sp x) hx
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

theorem blockCoord_cellOf (x : Fin n) (hx : (x : ℕ) < c.last) :
    blockCoord c (cellOf c x hx).1 (cellOf c x hx).2 = x := by
  have h := exists_blockPos (b := .sp) c (x := row .sp x) hx
  have e := Classical.choose_spec (Classical.choose_spec h)
  apply Fin.ext
  have e2 := congrArg Fin.val e
  exact e2

theorem cellOf_blockCoord (k : c.ends) (i : Fin (c.width k)) (hx) :
    cellOf c (blockCoord c k i) hx = ⟨k, i⟩ := by
  apply blockPos_injective (b := .sp) c
  apply Fin.ext
  have := congrArg Fin.val (blockCoord_cellOf c (blockCoord c k i) hx)
  exact this

/-- The torus character with the given restrictions to the blocks and to the residual
coordinates. -/
def assembleCharacter (χ : (k : c.ends) → TorusCharacter (c.width k))
    (χ' : TorusCharacter (n - c.last)) : TorusCharacter n := fun x =>
  if hx : (x : ℕ) < c.last then χ (cellOf c x hx).1 (cellOf c x hx).2
  else χ' ⟨x - c.last, by have := x.2; omega⟩

theorem blockCharacter_assembleCharacter (χ : (k : c.ends) → TorusCharacter (c.width k))
    (χ' : TorusCharacter (n - c.last)) (k : c.ends) :
    blockCharacter c (assembleCharacter c χ χ') k = χ k := by
  funext i
  have hx : ((blockCoord c k i : Fin n) : ℕ) < c.last := blockPos_lt_last (b := .sp) c k i
  change (if hx : ((blockCoord c k i : Fin n) : ℕ) < c.last then
      χ (cellOf c _ hx).1 (cellOf c _ hx).2 else _) = χ k i
  rw [dite_eq_left hx]
  have e := cellOf_blockCoord c k i hx
  generalize cellOf c (blockCoord c k i) hx = s at e
  subst e
  rfl

theorem residualCharacter_assembleCharacter (χ : (k : c.ends) → TorusCharacter (c.width k))
    (χ' : TorusCharacter (n - c.last)) :
    residualCharacter c (assembleCharacter c χ χ') = χ' := by
  funext j
  have hx : ¬ ((residualCoord c j : Fin n) : ℕ) < c.last := by
    change ¬ c.last + (j : ℕ) < c.last
    omega
  change (if hx : ((residualCoord c j : Fin n) : ℕ) < c.last then _ else
      χ' ⟨(residualCoord c j : ℕ) - c.last, _⟩) = χ' j
  rw [dite_eq_right hx]
  congr 1
  apply Fin.ext
  change c.last + (j : ℕ) - c.last = j
  omega

/-- A torus character is assembled from its restrictions. -/
theorem assembleCharacter_restrict (χ : TorusCharacter n) :
    assembleCharacter c (blockCharacter c χ) (residualCharacter c χ) = χ := by
  funext x
  by_cases hx : (x : ℕ) < c.last
  · change (if hx : (x : ℕ) < c.last then
      χ (blockCoord c (cellOf c x hx).1 (cellOf c x hx).2) else _) = χ x
    rw [dite_eq_left hx, blockCoord_cellOf]
  · change (if hx : (x : ℕ) < c.last then _ else
      χ (residualCoord c ⟨x - c.last, _⟩)) = χ x
    rw [dite_eq_right hx]
    congr 1
    apply Fin.ext
    change c.last + ((x : ℕ) - c.last) = x
    omega

end Characters

/-! ### The block embedding of the dual Levi subgroup -/

section Levi

variable {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- **The diagonal torus in Levi coordinates**: the block matrix of the diagonal blocks and the
diagonal of the residual coordinates is the diagonal matrix. -/
theorem leviHom_diagonal (b : Family) {F : Type u} [Field F] (t : Fin n → Fˣ) :
    leviHom b c F ((fun k => glDiagonal (c.width k) fun i => t (blockCoord c k i)),
      diagonal b fun j => t (residualCoord c j)) = diagonal b t := by
  ext x y
  obtain ⟨u, rfl⟩ := cellPos_surjective (b := b) c x
  obtain ⟨v, rfl⟩ := cellPos_surjective (b := b) c y
  rw [leviHom_apply]
  change _ = Matrix.diagonal (fun x => (weight b x t : F)) _ _
  simp only [Matrix.diagonal_apply, (cellPos_injective c).eq_iff]
  rcases u with ⟨k, i⟩ | x | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | y | ⟨k', j⟩
  · rw [coordMatrix_inl]
    by_cases hk : k = k'
    · subst hk
      rw [cellMatrix_apply_eq, coe_glDiagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp [cellPos, weight_blockPos]
      · simp [hij]
    · rw [cellMatrix_apply_ne c _ (show (⟨k, i⟩ : Cell c).1 ≠ (⟨k', j⟩ : Cell c).1 from hk)]
      simp [hk]
  · simp [coordMatrix]
  · simp [coordMatrix]
  · simp [coordMatrix]
  · rw [coordMatrix_mid]
    change Matrix.diagonal (fun x => (weight b x fun j => t (residualCoord c j) : F)) x y = _
    rw [Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [cellPos, weight_middlePos]
    · simp [hxy]
  · simp [coordMatrix]
  · simp [coordMatrix]
  · simp [coordMatrix]
  · rw [coordMatrix_inr]
    by_cases hk : k = k'
    · subst hk
      rw [cellMatrix_apply_eq, Pi.inv_apply, ← map_inv, coe_glDiagonal, Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij
        simp [cellPos, weight_rev_blockPos]
      · simp [hij, Ne.symm hij]
    · rw [cellMatrix_apply_ne c _
        (show (⟨k', j⟩ : Cell c).1 ≠ (⟨k, i⟩ : Cell c).1 from Ne.symm hk)]
      simp [hk]

/-- The block embedding `∏_k GL_{width k}(ℂ) × G_{n - c.last}(ℂ) → G_n(ℂ)` of the standard
Levi subgroup of the cuts `c`, through the Levi isomorphism `leviEquiv`. -/
def leviEmbedding (b : Family) : c.Blocks ℂ × points b (n - c.last) ℂ →* points b n ℂ :=
  (leviM b c ℂ).subtype.comp (leviEquiv (b := b) (F := ℂ) c).toMonoidHom

theorem coe_leviEmbedding (b : Family) (p : c.Blocks ℂ × points b (n - c.last) ℂ) :
    (leviEmbedding c b p : GeneralLinear (size b n) ℂ) =
      leviHom b c ℂ (p.1, (p.2 : GeneralLinear (size b (n - c.last)) ℂ)) := rfl

/-- The parameter of a family of block parameters and a residual parameter, through the block
embedding of the Levi subgroup. -/
def leviParameter (b : Family) (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)
    (ψ : ComplexWeil →* points b (n - c.last) ℂ) : ComplexWeil →* points b n ℂ :=
  (leviEmbedding c b).comp ((MonoidHom.pi φ).prod ψ)

theorem coe_leviParameter (b : Family) (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)
    (ψ : ComplexWeil →* points b (n - c.last) ℂ) (z : ComplexWeil) :
    (leviParameter c b φ ψ z : GeneralLinear (size b n) ℂ) =
      leviHom b c ℂ ((fun k => φ k z), (ψ z : GeneralLinear (size b (n - c.last)) ℂ)) := rfl

/-- **Block decomposition of the torus parameter**: the diagonal parameter of `χ` is the image
under the Levi embedding of the diagonal parameters of its restrictions. -/
theorem leviParameter_bcParameter (b : Family) (χ : TorusCharacter n) :
    leviParameter c b (fun k => glParameter (blockCharacter c χ k))
      (bcParameter b (residualCharacter c χ)) = bcParameter b χ := by
  ext z : 1
  apply Subtype.ext
  rw [coe_leviParameter, coe_bcParameter]
  exact leviHom_diagonal c b (torusValue χ z)

/-- Conjugation of the blocks in `GL` and of the residual part in the smaller group gives a
conjugation in the group. -/
theorem conjugateIn_leviParameter (b : Family)
    {φ φ' : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    {ψ ψ' : ComplexWeil →* points b (n - c.last) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z, φ' k z = g * φ k z * g⁻¹)
    (hψ : ConjugateIn (points b (n - c.last) ℂ) ψ ψ') :
    ConjugateIn (points b n ℂ) (leviParameter c b φ ψ) (leviParameter c b φ' ψ') := by
  choose g hg using hφ
  obtain ⟨h, hh, hψ⟩ := hψ
  refine ⟨leviHom b c ℂ (g, h), (leviHom_mem_points_iff c g h).mpr hh, fun z => ?_⟩
  rw [coe_leviParameter, coe_leviParameter, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  refine Prod.ext (funext fun k => ?_) (hψ z)
  exact hg k z

variable {b : Family}

/-- **Compatibility with induction from a standard Levi subgroup**: let `π` be unitarily
equivalent to `I(χ)` with `χ` unitary. If each block parameter `φ k` is `GL`-conjugate to the
diagonal parameter of the restriction of `χ` to the block of `k`, and `ψ` is conjugate in the
smaller dual group to the diagonal parameter of the residual restriction of `χ`, then the
image of `(φ, ψ)` under the Levi embedding of the dual group is a parameter of `π`. -/
theorem isBCParameter_leviParameter {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {d : Fin n → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (he : IsUnitaryEquivalent π (bcPrincipalSeries b d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ}
    (hψ : ConjugateIn (points (dualFamily b) (n - c.last) ℂ)
      (dualParameter b (residualCharacter c (dataCharacter d))) ψ) :
    IsBCParameter b π (leviParameter c (dualFamily b) φ ψ) := by
  refine ⟨d, hd, he, ?_⟩
  have h := conjugateIn_leviParameter c (dualFamily b) hφ hψ
  rwa [leviParameter_bcParameter] at h

/-- The same with the residual parameter given as a parameter of a representation of the
smaller group: its characters are Weyl conjugate to the residual restriction of `χ`. -/
theorem isBCParameter_leviParameter_of_isBCParameter
    (hD : BCPrincipalSeriesDisjointStatement b (n - c.last))
    {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {d : Fin n → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (he : IsUnitaryEquivalent π (bcPrincipalSeries b d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {π' : HilbertRepresentation.{0, w} (points b (n - c.last) ℂ)}
    {ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ} (hψ : IsBCParameter b π' ψ)
    {d' : Fin (n - c.last) → ComplexCharacterData}
    (hd' : dataCharacter d' = residualCharacter c (dataCharacter d))
    (he' : IsUnitaryEquivalent π' (bcPrincipalSeries b d')) :
    IsBCParameter b π (leviParameter c (dualFamily b) φ ψ) := by
  have hu : IsUnitary (dataCharacter d') := by
    rw [hd']
    exact hd.residualCharacter c
  have hc := (hψ.conjugateIn hD (IsBCParameter.of_isUnitaryEquivalent he'
    (isBCParameter_bcPrincipalSeries d' hu))).symm
  rw [hd'] at hc
  exact isBCParameter_leviParameter c hd he hφ hc

end Levi

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
