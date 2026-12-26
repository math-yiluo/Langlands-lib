import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalLeviParameter

/-! # Parameters through standard Levi subgroups of the split even special orthogonal groups

For a set of cuts `c` of `m + 1` with a nonempty residual part, of rank `m' + 1`, the standard
Levi subgroup of `SO_{2m+2}` is `∏_{k ∈ c.ends} GL_{width k} × SO_{2m'+2}`, and the dual group
is again `SO_{2m+2}`. The block matrices of `SplitBC.LeviBlocks.leviHom` for the family `.sp`
preserve the split symmetric form exactly when the residual block does. The diagonal parameter
of a torus character is the image of the diagonal parameters of its restrictions, and
parameters conjugate to these block parameters give a parameter of `I(χ)`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe w

/-! ### The split symmetric form in every rank -/

section Form

variable (N : ℕ)

/-- The antidiagonal matrix of ones on the coordinates `SplitBC.Index .sp N`, the Gram matrix of
the split symmetric form in dimension `2N`. -/
def splitForm : Mat .sp N ℂ := Matrix.of fun x y => if y = x.rev then 1 else 0

theorem splitForm_succ (m : ℕ) : splitForm (m + 1) = evenForm m := rfl

variable {N}

theorem splitForm_mul_apply (M : Mat .sp N ℂ) (x y : Index .sp N) :
    (splitForm N * M) x y = M x.rev y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.rev]
  · simp [splitForm]
  · intro z _ hz
    simp [splitForm, hz]
  · simp

theorem transpose_mul_splitForm_apply (M : Mat .sp N ℂ) (x y : Index .sp N) :
    (Mᵀ * splitForm N) x y = M y.rev x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y.rev]
  · simp [splitForm]
  · intro z _ hz
    have hy : y ≠ z.rev := fun h => hz (by rw [h, Fin.rev_rev])
    simp [splitForm, hy]
  · simp

/-- The entry form of the condition that `g` preserves the split symmetric form:
`g_{x̄ y} = (g⁻¹)_{ȳ x}`, where `x̄` is the reversed coordinate. -/
def PreservesSplit (g : GeneralLinear (size .sp N) ℂ) : Prop :=
  ∀ x y : Index .sp N, (g : Mat .sp N ℂ) x.rev y =
    ((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ) y.rev x

theorem preservesSplit_iff (g : GeneralLinear (size .sp N) ℂ) :
    PreservesSplit g ↔ (g : Mat .sp N ℂ)ᵀ * splitForm N * g = splitForm N := by
  have hGH : (g : Mat .sp N ℂ) * ((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hHG : ((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ) * (g : Mat .sp N ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have key : PreservesSplit g ↔ splitForm N * (g : Mat .sp N ℂ) =
      ((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ)ᵀ * splitForm N := by
    constructor
    · intro h
      ext x y
      rw [splitForm_mul_apply, transpose_mul_splitForm_apply]
      exact h x y
    · intro h x y
      have h' : (splitForm N * (g : Mat .sp N ℂ)) x y =
          (((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ)ᵀ * splitForm N) x y := by
        rw [h]
      rwa [splitForm_mul_apply, transpose_mul_splitForm_apply] at h'
  rw [key]
  constructor
  · intro h
    rw [mul_assoc, h, ← mul_assoc, ← Matrix.transpose_mul, hHG, Matrix.transpose_one, one_mul]
  · intro h
    calc splitForm N * (g : Mat .sp N ℂ)
        = (((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ)ᵀ * (g : Mat .sp N ℂ)ᵀ) *
            splitForm N * g := by
          rw [← Matrix.transpose_mul, hGH, Matrix.transpose_one, one_mul]
      _ = ((g⁻¹ : GeneralLinear (size .sp N) ℂ) : Mat .sp N ℂ)ᵀ *
            ((g : Mat .sp N ℂ)ᵀ * splitForm N * g) := by
          simp only [mul_assoc]
      _ = _ := by rw [h]

/-- Membership in `SO_{2m+2}(ℂ)` in terms of the entry condition and the determinant. -/
theorem mem_evenSO_iff_preservesSplit (m : ℕ) (g : GeneralLinear (size .sp (m + 1)) ℂ) :
    g ∈ evenSO m true ℂ ↔ PreservesSplit g ∧ (g : Mat .sp (m + 1) ℂ).det = 1 := by
  constructor
  · intro hg
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hg
    rw [mem_isometries, evenGram_eq] at h1
    rw [MonoidHom.mem_ker, Units.ext_iff] at h2
    exact ⟨(preservesSplit_iff g).mpr h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mem_evenSO_of m g ((preservesSplit_iff g).mp h1) h2

/-- The block matrices of the Levi subgroup of the cuts `c` preserve the split symmetric form
when the residual block does. -/
theorem preservesSplit_leviHom {n : ℕ} (c : EvenOrthogonal.Cuts n) (a : c.Blocks ℂ)
    (h : GeneralLinear (size .sp (n - c.last)) ℂ) (hh : PreservesSplit h) :
    PreservesSplit (leviHom .sp c ℂ (a, h)) := by
  intro x y
  obtain ⟨u, rfl⟩ := cellPos_surjective (b := .sp) c x
  obtain ⟨v, rfl⟩ := cellPos_surjective (b := .sp) c y
  rw [← map_inv (leviHom .sp c ℂ), Prod.inv_mk, ← cellPos_swap, ← cellPos_swap, leviHom_apply,
    leviHom_apply]
  rcases u with s | p | s <;> rcases v with t | q | t
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]
  · simp only [cellSwap, coordMatrix_inr, coordMatrix_inl]
  · simp [cellSwap, coordMatrix]
  · simp only [cellSwap, coordMatrix_mid]
    exact hh p q
  · simp [cellSwap, coordMatrix]
  · simp only [cellSwap, coordMatrix_inr, coordMatrix_inl, inv_inv]
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]

end Form

/-! ### Change of rank -/

section Cast

/-- The identification of `GL_{2N}` with `GL_{2N'}` along an equality `N = N'`. -/
def castGL {N N' : ℕ} (h : N = N') :
    GeneralLinear (size .sp N) ℂ ≃* GeneralLinear (size .sp N') ℂ := by
  subst h
  exact MulEquiv.refl _

theorem castGL_diagonal {N N' : ℕ} (h : N = N') (t : Fin N → ℂˣ) :
    castGL h (diagonal .sp t) = diagonal .sp fun j => t (Fin.cast h.symm j) := by
  subst h
  rfl

theorem preservesSplit_castGL {N N' : ℕ} (h : N = N') (g : GeneralLinear (size .sp N) ℂ) :
    PreservesSplit (castGL h g) ↔ PreservesSplit g := by
  subst h
  rfl

theorem det_castGL {N N' : ℕ} (h : N = N') (g : GeneralLinear (size .sp N) ℂ) :
    ((castGL h g : GeneralLinear (size .sp N') ℂ) : Mat .sp N' ℂ).det = (g : Mat .sp N ℂ).det := by
  subst h
  rfl

end Cast

/-! ### The block embedding of the Levi subgroup of `SO_{2m+2}` -/

section EvenLevi

variable {m : ℕ} (c : EvenOrthogonal.Cuts (m + 1)) {m' : ℕ} (hm : m + 1 - c.last = m' + 1)

/-- The block matrix of `GL` blocks and an element of `SO_{2m'+2}(ℂ)` lies in `SO_{2m+2}(ℂ)`. -/
theorem leviHom_mem_evenSO (a : c.Blocks ℂ) {h : GeneralLinear (size .sp (m' + 1)) ℂ}
    (hh : h ∈ evenSO m' true ℂ) : leviHom .sp c ℂ (a, castGL hm.symm h) ∈ evenSO m true ℂ := by
  rw [mem_evenSO_iff_preservesSplit] at hh ⊢
  refine ⟨preservesSplit_leviHom c a _ ((preservesSplit_castGL _ _).mpr hh.1), ?_⟩
  rw [det_leviHom, det_castGL]
  exact hh.2

/-- The block embedding `∏_k GL_{width k}(ℂ) × SO_{2m'+2}(ℂ) → SO_{2m+2}(ℂ)` of the standard
Levi subgroup of the cuts `c`. -/
def evenLeviEmbedding : c.Blocks ℂ × evenSO m' true ℂ →* evenSO m true ℂ :=
  ((leviHom .sp c ℂ).comp ((MonoidHom.id _).prodMap
    ((castGL hm.symm).toMonoidHom.comp (evenSO m' true ℂ).subtype))).codRestrict
    (evenSO m true ℂ) fun p => leviHom_mem_evenSO c hm p.1 p.2.2

theorem coe_evenLeviEmbedding (p : c.Blocks ℂ × evenSO m' true ℂ) :
    (evenLeviEmbedding c hm p : GeneralLinear (size .sp (m + 1)) ℂ) =
      leviHom .sp c ℂ (p.1, castGL hm.symm p.2) := rfl

/-- The restriction of a torus character to the residual coordinates, indexed by
`Fin (m' + 1)`. -/
def evenResidualCharacter (χ : TorusCharacter (m + 1)) : TorusCharacter (m' + 1) :=
  fun j => residualCharacter c χ (Fin.cast hm.symm j)

theorem IsUnitary.evenResidualCharacter {χ : TorusCharacter (m + 1)} (hχ : IsUnitary χ) :
    IsUnitary (ComplexClassical.evenResidualCharacter c hm χ) :=
  fun _ z => hχ _ z

/-- The parameter of a family of block parameters and a residual parameter, through the block
embedding of the Levi subgroup of `SO_{2m+2}`. -/
def evenLeviParameter
    (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)
    (ψ : ComplexWeil →* evenSO m' true ℂ) : ComplexWeil →* evenSO m true ℂ :=
  (evenLeviEmbedding c hm).comp ((MonoidHom.pi φ).prod ψ)

theorem coe_evenLeviParameter
    (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)
    (ψ : ComplexWeil →* evenSO m' true ℂ) (z : ComplexWeil) :
    (evenLeviParameter c hm φ ψ z : GeneralLinear (size .sp (m + 1)) ℂ) =
      leviHom .sp c ℂ ((fun k => φ k z), castGL hm.symm (ψ z)) := rfl

/-- **Block decomposition of the torus parameter of `SO_{2m+2}`**: the diagonal parameter of
`χ` is the image under the Levi embedding of the diagonal parameters of its restrictions. -/
theorem evenLeviParameter_evenParameter (χ : TorusCharacter (m + 1)) :
    evenLeviParameter c hm (fun k => glParameter (blockCharacter c χ k))
      (evenParameter m' (evenResidualCharacter c hm χ)) = evenParameter m χ := by
  ext z : 1
  apply Subtype.ext
  rw [coe_evenLeviParameter, coe_evenParameter, coe_evenParameter, castGL_diagonal]
  exact leviHom_diagonal c .sp (torusValue χ z)

/-- Conjugation of the blocks in `GL` and of the residual part in `SO_{2m'+2}(ℂ)` gives a
conjugation in `SO_{2m+2}(ℂ)`. -/
theorem conjugateIn_evenLeviParameter
    {φ φ' : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    {ψ ψ' : ComplexWeil →* evenSO m' true ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ' k z = g * φ k z * g⁻¹)
    (hψ : ConjugateIn (evenSO m' true ℂ) ψ ψ') :
    ConjugateIn (evenSO m true ℂ) (evenLeviParameter c hm φ ψ) (evenLeviParameter c hm φ' ψ') := by
  choose g hg using hφ
  obtain ⟨h, hh, hψ⟩ := hψ
  refine ⟨leviHom .sp c ℂ (g, castGL hm.symm h), leviHom_mem_evenSO c hm g hh, fun z => ?_⟩
  rw [coe_evenLeviParameter, coe_evenLeviParameter, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  refine Prod.ext (funext fun k => ?_) ?_
  · exact hg k z
  · change castGL hm.symm (ψ' z : GeneralLinear (size .sp (m' + 1)) ℂ) =
      castGL hm.symm h * castGL hm.symm (ψ z : GeneralLinear (size .sp (m' + 1)) ℂ) *
        (castGL hm.symm h)⁻¹
    rw [hψ z, map_mul, map_mul, map_inv]

/-- **Compatibility with induction from a standard Levi subgroup of `SO_{2m+2}`**: let `π` be
unitarily equivalent to `I(χ)` with `χ` unitary. If each block parameter `φ k` is
`GL`-conjugate to the diagonal parameter of the restriction of `χ` to the block of `k`, and `ψ`
is conjugate in `SO_{2m'+2}(ℂ)` to the diagonal parameter of the residual restriction of `χ`,
then the image of `(φ, ψ)` under the Levi embedding is a parameter of `π`. -/
theorem isEvenParameter_evenLeviParameter {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {d : Fin (m + 1) → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (he : IsUnitaryEquivalent π (evenPrincipalSeries m d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {ψ : ComplexWeil →* evenSO m' true ℂ}
    (hψ : ConjugateIn (evenSO m' true ℂ)
      (evenParameter m' (evenResidualCharacter c hm (dataCharacter d))) ψ) :
    IsEvenParameter m π (evenLeviParameter c hm φ ψ) := by
  refine ⟨d, hd, he, ?_⟩
  have h := conjugateIn_evenLeviParameter c hm hφ hψ
  rwa [evenLeviParameter_evenParameter] at h

/-- The same with the residual parameter given as a parameter of a representation of
`SO_{2m'+2}(ℂ)`. -/
theorem isEvenParameter_evenLeviParameter_of_isEvenParameter
    (hD : EvenPrincipalSeriesDisjointStatement m')
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {d : Fin (m + 1) → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (he : IsUnitaryEquivalent π (evenPrincipalSeries m d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {π' : HilbertRepresentation.{0, w} (evenSO m' true ℂ)}
    {ψ : ComplexWeil →* evenSO m' true ℂ} (hψ : IsEvenParameter m' π' ψ)
    {d' : Fin (m' + 1) → ComplexCharacterData}
    (hd' : dataCharacter d' = evenResidualCharacter c hm (dataCharacter d))
    (he' : IsUnitaryEquivalent π' (evenPrincipalSeries m' d')) :
    IsEvenParameter m π (evenLeviParameter c hm φ ψ) := by
  have hu : IsUnitary (dataCharacter d') := by
    rw [hd']
    exact hd.evenResidualCharacter c hm
  have hc := (hψ.conjugateIn hD (IsEvenParameter.of_isUnitaryEquivalent he'
    (isEvenParameter_evenPrincipalSeries d' hu))).symm
  rw [hd'] at hc
  exact isEvenParameter_evenLeviParameter c hm hd he hφ hc

end EvenLevi

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
