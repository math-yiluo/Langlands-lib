import Langlands.BaseChange.ParahoricCosetConstantTerm

/-!
# Un-averaged constant terms of characteristic functions of entrywise-defined cosets

Let `P = L U` be a standard block parabolic subgroup of `GL_n`. A set `S` of invertible matrices
is *closed under block-diagonal parts* if `ℓ u ∈ S` with `ℓ ∈ L`, `u ∈ U` forces `ℓ ∈ S`. Sets
cut out by conditions on the individual entries of `x` and of `x⁻¹`, each allowing the entry
`0`, have this property: the diagonal blocks of `ℓ u` and of `(ℓ u)⁻¹` are those of `ℓ` and
`ℓ⁻¹`, and the other entries of `ℓ` and `ℓ⁻¹` vanish. For such a set of the form
`S = {x | a x b ∈ J}` with `J` an open subgroup of `GL_n(E)`, the un-averaged constant term
`ℓ ↦ δ_P(ℓ)^{1/2} ∫_U 1_S(ℓ u) du` is `δ_P(ℓ)^{1/2} mes(U ∩ b J b⁻¹)` on `L ∩ S` and `0` off it.
This is the second step of the proof of Waldspurger's lemma IV 3 (i). See the paired Markdown.
-/

noncomputable section

open MeasureTheory Topology Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear ParabolicConstantTerm
  ParahoricCosetConstantTerm

namespace BlockDiagonalCoset

section Entrywise

variable {R : Type*} [CommRing R] {n : ℕ} (B : BlockShape n)

/-- `S` contains the block-diagonal part `ℓ` of each of its elements `ℓ u` with `ℓ` in the Levi
and `u` in the unipotent radical. -/
def BlockDiagonalClosed (S : Set (GeneralLinear n R)) : Prop :=
  ∀ (ℓ : B.Levi R) (u : B.unipotentRadical R),
    B.leviEmbedding R ℓ * ((u : B.parabolic R) : GeneralLinear n R) ∈ S →
      B.leviEmbedding R ℓ ∈ S

/-- The invertible matrices `x` whose entries `x p q` lie in `A p q` and whose inverse has
entries `x⁻¹ p q` in `A' p q`. -/
def entrywiseSet (A A' : Fin n → Fin n → Set R) : Set (GeneralLinear n R) :=
  {x | (∀ p q, x p q ∈ A p q) ∧ ∀ p q, (x⁻¹ : GeneralLinear n R) p q ∈ A' p q}

/-- If the entries of a parabolic element lie in sets containing `0`, so do the entries of its
block-diagonal part. -/
theorem leviEmbedding_leviProjection_mem (A : Fin n → Fin n → Set R) (hA : ∀ p q, 0 ∈ A p q)
    (g : B.parabolic R) (hg : ∀ p q, (g : GeneralLinear n R) p q ∈ A p q) :
    ∀ p q, B.leviEmbedding R (B.leviProjection R g) p q ∈ A p q := by
  intro p q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective q
  by_cases hij : i = j
  · subst hij
    have h := B.leviEmbedding_apply_same R (B.leviProjection R g) i a b
    rw [BlockShape.leviProjection_apply] at h
    change B.leviEmbedding R (B.leviProjection R g) (B.index i a) (B.index i b) ∈ _
    rw [h]
    exact hg _ _
  · change B.leviEmbedding R (B.leviProjection R g) (B.index i a) (B.index j b) ∈ _
    rw [B.leviEmbedding_apply_ne R _ a b hij]
    exact hA _ _

/-- **Entrywise-defined sets are closed under block-diagonal parts.** -/
theorem blockDiagonalClosed_entrywiseSet (A A' : Fin n → Fin n → Set R)
    (hA : ∀ p q, 0 ∈ A p q) (hA' : ∀ p q, 0 ∈ A' p q) :
    BlockDiagonalClosed B (entrywiseSet A A') := by
  rintro ℓ u ⟨h1, h2⟩
  let g : B.parabolic R := B.leviInParabolic R ℓ * (u : B.parabolic R)
  have hu : B.leviProjection R (u : B.parabolic R) = 1 := u.property
  have hproj : B.leviProjection R g = ℓ := by
    simp only [g, map_mul, BlockShape.leviProjection_section, hu, mul_one]
  have hproj' : B.leviProjection R g⁻¹ = ℓ⁻¹ := by rw [map_inv, hproj]
  refine ⟨?_, ?_⟩
  · have := leviEmbedding_leviProjection_mem B A hA g h1
    rwa [hproj] at this
  · have := leviEmbedding_leviProjection_mem B A' hA' g⁻¹ h2
    rwa [hproj', map_inv] at this

end Entrywise

universe uE

variable (E : Type uE) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]

open Classical in
/-- **The un-averaged constant term of the characteristic function of `{x | a x b ∈ J}`.** Let
`J` be an open subgroup of `GL_n(E)` and `a, b ∈ GL_n(E)` such that `S = {x | a x b ∈ J}` is
closed under block-diagonal parts. Then the un-averaged constant term of the characteristic
function of `S` is `δ_P(ℓ)^{1/2} mes{u ∈ U | b⁻¹ u b ∈ J}` at `ℓ ∈ L ∩ S` and `0` at the other
points of `L`. -/
theorem radicalConstantTerm_indicator (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E))) (a b : GeneralLinear n E)
    (hS : BlockDiagonalClosed B {x : GeneralLinear n E | a * x * b ∈ J})
    (ψ : SchwartzBruhat (GeneralLinear n E)) (hψ : ∀ x, ψ x = if a * x * b ∈ J then 1 else 0)
    (ℓ : B.Levi E) :
    radicalConstantTerm E B ψ ℓ =
      if a * B.leviEmbedding E ℓ * b ∈ J then
        ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) *
          ((standardRadicalHaar E B).real
            {u : B.unipotentRadical E | b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b ∈ J} :
              ℂ)
      else 0 := by
  rw [radicalConstantTerm_apply]
  split_ifs with h
  · congr 1
    have hset : MeasurableSet
        {u : B.unipotentRadical E | b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b ∈ J} :=
      (hJ.preimage (((continuous_const.mul
        (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const))).measurableSet
    have hfun : (fun u : B.unipotentRadical E =>
        ψ (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E))) =
        {u : B.unipotentRadical E | b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b ∈ J}.indicator
          (fun _ => (1 : ℂ)) := by
      funext u
      rw [hψ, Set.indicator_apply]
      have hiff : a * (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) * b ∈ J ↔
          b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b ∈ J := by
        have he : a * (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) * b =
            (a * B.leviEmbedding E ℓ * b) * (b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b) := by
          group
        rw [he]
        exact Subgroup.mul_mem_cancel_left J h
      simp only [Set.mem_ofPred_eq, hiff]
    rw [hfun, integral_indicator_const _ hset, Complex.real_smul, mul_one]
  · have hzero : ∀ u : B.unipotentRadical E,
        ψ (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) = 0 := by
      intro u
      rw [hψ, ite_eq_right_iff]
      intro hu
      exact absurd (hS ℓ u hu) h
    simp only [hzero, integral_zero, mul_zero]

end BlockDiagonalCoset

open BlockDiagonalCoset

universe u

open Classical in
/-- **Constant terms of characteristic functions of entrywise-defined cosets.** Let `E` be a
nonarchimedean local field, `P = L U` the standard parabolic of a block shape `B` of `GL_n`.
1. If `A p q` and `A' p q` all contain `0`, then the set of invertible matrices `x` with
   `x p q ∈ A p q` and `x⁻¹ p q ∈ A' p q` for all `p, q` contains the block-diagonal part `ℓ`
   of each of its elements `ℓ u` (`ℓ ∈ L`, `u ∈ U`).
2. Let `J` be an open subgroup of `GL_n(E)` and `a, b ∈ GL_n(E)` such that
   `S = {x | a x b ∈ J}` has this property, and let `ψ` be the characteristic function of `S`.
   Then `δ_P(ℓ)^{1/2} ∫_U ψ(ℓ u) du` equals `δ_P(ℓ)^{1/2} mes{u ∈ U | b⁻¹ u b ∈ J}` for
   `ℓ ∈ L ∩ S` and `0` for the other `ℓ ∈ L`. -/
def BlockDiagonalCosetConstantTermStatement : Prop :=
  (∀ (R : Type u) [CommRing R] {n : ℕ} (B : BlockShape n) (A A' : Fin n → Fin n → Set R),
    (∀ p q, 0 ∈ A p q) → (∀ p q, 0 ∈ A' p q) →
      BlockDiagonalClosed B (entrywiseSet A A')) ∧
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {n : ℕ} (B : BlockShape n)
    [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]
    (J : Subgroup (GeneralLinear n E)), IsOpen (J : Set (GeneralLinear n E)) →
    ∀ (a b : GeneralLinear n E), BlockDiagonalClosed B {x : GeneralLinear n E | a * x * b ∈ J} →
    ∀ (ψ : SchwartzBruhat (GeneralLinear n E)), (∀ x, ψ x = if a * x * b ∈ J then 1 else 0) →
    ∀ ℓ : B.Levi E,
      ParahoricCosetConstantTerm.radicalConstantTerm E B ψ ℓ =
        if a * B.leviEmbedding E ℓ * b ∈ J then
          ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) *
            ((standardRadicalHaar E B).real
              {u : B.unipotentRadical E |
                b⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * b ∈ J} : ℂ)
        else 0

theorem blockDiagonalCosetConstantTerm : BlockDiagonalCosetConstantTermStatement.{u} :=
  ⟨fun _ _ _ B A A' hA hA' => blockDiagonalClosed_entrywiseSet B A A' hA hA',
    fun E _ _ _ _ _ B _ _ J hJ a b hS ψ hψ ℓ => by
      convert radicalConstantTerm_indicator E B J hJ a b hS ψ (fun x => by
        rw [hψ x]) ℓ⟩

end Langlands.BaseChange
