import Langlands.BaseChange.ParabolicCosetIndex
import Langlands.BaseChange.DiagonalChainCoset
import Langlands.BaseChange.ParabolicParahoricDoubleCosets
import Langlands.BaseChange.SubfieldOrbitalDescent

/-!
# The constant term of a parahoric rotation coset as a sum over double cosets

Let `E` be a nonarchimedean local field, `K = GL_n(𝒪_E)`, `P = L U` a standard block parabolic
subgroup, `J ≤ K` an open subgroup and `z` an element such that the coset `zJ` is stable under
conjugation by `J`. Let `φ = [K : J] 1_{zJ}`. For a linear form `D` on test functions on the Levi invariant
under conjugation by `L ∩ K` and representatives `r_i ∈ K` of the double cosets `P \ PK / J`,

`D(φ^P) = ∑_i [L ∩ K : L ∩ r_i J r_i⁻¹] D(ψ_i)`, `ψ_i(ℓ) = δ_P(ℓ)^{1/2} 1[z⁻¹ r_i⁻¹ ℓ r_i ∈ J]`,

provided `r_i J r_i⁻¹` and `r_i z J r_i⁻¹` are closed under block-diagonal parts. For a standard
parahoric subgroup `J = I_C`, `z = ζ^{ν s}` with `C` shift-periodic and the permutation
representatives of the minimal double coset representatives, `L ∩ r_w z J r_w⁻¹` is the
coordinate chain coset of the jumps of `C` pulled back by `w`. This assembles formula (1) and
the constants of formula (5) in the proof of Waldspurger's lemma IV 3 (i). See the paired
Markdown.
-/

noncomputable section

open MeasureTheory Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear Langlands.Geometric
  ParabolicConstantTerm ParahoricCosetConstantTerm BlockDiagonalCoset ParabolicCosetIndex

namespace RotationCosetConstantTerm

universe uE

section Abstract

variable (E : Type uE) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]
  [MeasurableSpace (standardMaximalCompact E n)] [BorelSpace (standardMaximalCompact E n)]

omit [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)] in
/-- For an open subgroup `J ≤ K`, the Haar probability measure on `K` gives `J ∩ K` the volume
`[K : J ∩ K]⁻¹`. -/
theorem standardCompactHaar_real_mul_index (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E))) :
    (standardCompactHaar E n).real
        (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) *
      ((J.subgroupOf (standardMaximalCompact E n)).index : ℝ) = 1 := by
  have := finite_quotient E J hJ
  let := Fintype.ofFinite (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))
  have h := integral_conj_eq_sum E J hJ (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) 1
  simp only [integral_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    probReal_univ, one_smul] at h
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact_mod_cast h.symm

open Classical in
/-- **The constant term of a coset indicator, summed over double cosets.** Let `J ≤ K` be
open, let `z` satisfy `z⁻¹ j⁻¹ x j ∈ J ↔ z⁻¹ x ∈ J` for `j ∈ J`, and let
`φ = [K : J] 1_{zJ}`. Let `r_i ∈ K` represent the distinct double cosets `P r_i J` covering
`K`, with `r_i J r_i⁻¹` and `r_i z J r_i⁻¹` closed under block-diagonal parts. For every linear
form `D` on the Levi invariant under conjugation by `L ∩ K`,
`D(φ^P) = ∑_i [L ∩ K : L ∩ r_i J r_i⁻¹] D(ψ_i)` with
`ψ_i(ℓ) = δ_P(ℓ)^{1/2} 1[z⁻¹ r_i⁻¹ ℓ r_i ∈ J]`. -/
theorem distribution_constantTerm_eq_sum_relIndex (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E))) (hJK : J ≤ standardMaximalCompact E n)
    (z : GeneralLinear n E) (hzJ : ∀ j ∈ J, ∀ x, z⁻¹ * (j⁻¹ * x * j) ∈ J ↔ z⁻¹ * x ∈ J)
    (φ : SchwartzBruhat (GeneralLinear n E))
    (hφ : ∀ x, φ x = if z⁻¹ * x ∈ J then
      ((J.subgroupOf (standardMaximalCompact E n)).index : ℂ) else 0)
    {ι : Type*} [Fintype ι] (r : ι → GeneralLinear n E)
    (hrK : ∀ i, r i ∈ standardMaximalCompact E n)
    (hcover : ∀ k ∈ standardMaximalCompact E n,
      ∃ i, ∃ p ∈ B.parabolic E, ∃ j ∈ J, k = p * r i * j)
    (hdisj : ∀ i i', ∀ p ∈ B.parabolic E, ∀ j ∈ J, r i' = p * r i * j → i = i')
    (hcl : ∀ i, BlockDiagonalClosed B (General.conjugate J (r i) : Set (GeneralLinear n E)))
    (hS : ∀ i, BlockDiagonalClosed B {x : GeneralLinear n E | z⁻¹ * (r i)⁻¹ * x * r i ∈ J})
    (ψ : ι → SchwartzBruhat (B.Levi E))
    (hψ : ∀ i ℓ, ψ i ℓ = if z⁻¹ * (r i)⁻¹ * B.leviEmbedding E ℓ * r i ∈ J then
      ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) else 0)
    (D : Distribution (B.Levi E))
    (hD : ∀ l : B.Levi E, B.leviEmbedding E l ∈ standardMaximalCompact E n →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) :
    D (normalizedParabolicConstantTerm E B φ) =
      ∑ i, ((General.conjugate J (r i)).relIndex
        (standardMaximalCompact E n ⊓ B.leviSubgroup E) : ℂ) * D (ψ i) := by
  classical
  have := finite_quotient E J hJ
  let := Fintype.ofFinite (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))
  -- a double-coset index for every coset `qJ`
  have hcov' : ∀ q : (standardMaximalCompact E n) ⧸ J.subgroupOf (standardMaximalCompact E n), ∃ i, ∃ p ∈ B.parabolic E, ∃ j ∈ J,
      ((Quotient.out q : (standardMaximalCompact E n)) : GeneralLinear n E) = p * r i * j :=
    fun q => hcover _ (Quotient.out q).2
  choose idx p hp j hj hq using hcov'
  -- `φ` is invariant under conjugation by `J`
  have hφJ : ∀ j ∈ J, ∀ x, φ (j⁻¹ * x * j) = φ x := by
    intro j hj x
    rw [hφ, hφ]
    exact if_congr (hzJ j hj x) rfl rfl
  -- the representatives `r (idx q)` satisfy the hypothesis of the averaging formula
  have hr : ∀ q, ∃ l : B.Levi E, ∃ v : B.unipotentRadical E, ∃ j' ∈ J,
      B.leviEmbedding E l ∈ (standardMaximalCompact E n) ∧ ((v : B.parabolic E) : GeneralLinear n E) ∈ (standardMaximalCompact E n) ∧
      ((Quotient.out q : (standardMaximalCompact E n)) : GeneralLinear n E) =
        B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E) * r (idx q) * j' := by
    intro q
    have hpK : p q ∈ (standardMaximalCompact E n) := by
      have : p q = ((Quotient.out q : (standardMaximalCompact E n)) : GeneralLinear n E) * (j q)⁻¹ * (r (idx q))⁻¹ := by
        rw [hq q]; group
      rw [this]
      exact (standardMaximalCompact E n).mul_mem ((standardMaximalCompact E n).mul_mem (Quotient.out q).2 ((standardMaximalCompact E n).inv_mem (hJK (hj q))))
        ((standardMaximalCompact E n).inv_mem (hrK _))
    let g : B.parabolic E := ⟨p q, hp q⟩
    let l := B.leviProjection E g
    let u : B.parabolic E := (B.leviInParabolic E l)⁻¹ * g
    have hu : u ∈ B.unipotentRadical E := by
      change B.leviProjection E u = 1
      simp only [u, map_mul, map_inv, B.leviProjection_section, l, inv_mul_cancel]
    have hlK : B.leviEmbedding E l ∈ (standardMaximalCompact E n) :=
      leviPart_mem_of_closed B (blockDiagonalClosed_standardMaximalCompact E B) g hpK
    have huval : ((⟨u, hu⟩ : B.unipotentRadical E) : B.parabolic E).val =
        (B.leviEmbedding E l)⁻¹ * p q := rfl
    refine ⟨l, ⟨u, hu⟩, j q, hj q, hlK, ?_, ?_⟩
    · rw [huval]
      exact (standardMaximalCompact E n).mul_mem ((standardMaximalCompact E n).inv_mem hlK) hpK
    · rw [huval, mul_inv_cancel_left]
      exact hq q
  rw [distribution_normalizedParabolicConstantTerm_eq_sum E B J hJ φ hφJ D hD
    (fun q => r (idx q)) hr]
  -- each summand is a multiple of `ψ`
  set c : ℂ := ((J.subgroupOf (standardMaximalCompact E n)).index : ℂ) with hc
  set vol : ι → ℝ := fun i => (standardRadicalHaar E B).real
    {u : B.unipotentRadical E | (r i)⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) * r i ∈ J}
    with hvol
  have hc0 : c ≠ 0 := by
    rw [hc, Nat.cast_ne_zero]
    exact Subgroup.index_ne_zero_of_finite
  have hterm : ∀ i, radicalConstantTerm E B (conj E (r i) φ) = (c * (vol i : ℂ)) • ψ i := by
    intro i
    let χ := c⁻¹ • conj E (r i) φ
    have hχ : ∀ x, χ x = if z⁻¹ * (r i)⁻¹ * x * r i ∈ J then 1 else 0 := by
      intro x
      change c⁻¹ * conj E (r i) φ x = _
      rw [conj_apply, hφ]
      simp only [mul_assoc]
      split_ifs
      · exact inv_mul_cancel₀ hc0
      · exact mul_zero _
    have hconj : conj E (r i) φ = c • χ := by
      simp only [χ, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [hconj, map_smul]
    apply schwartzBruhat_ext
    intro ℓ
    change c * radicalConstantTerm E B χ ℓ = (c * (vol i : ℂ)) * ψ i ℓ
    rw [radicalConstantTerm_indicator E B J hJ _ _ (hS i) χ hχ ℓ, hψ]
    split_ifs
    · simp only [hvol]; ring
    · ring
  simp_rw [hterm, map_smul, smul_eq_mul]
  -- regroup by double coset
  have hmes := standardCompactHaar_real_mul_index E J hJ
  have hfib : ∀ i, (({q : (standardMaximalCompact E n) ⧸ J.subgroupOf (standardMaximalCompact E n) | ∃ p ∈ B.parabolic E, ∃ j ∈ J,
      ((Quotient.out q : (standardMaximalCompact E n)) : GeneralLinear n E) = p * r i * j}.ncard : ℕ) : ℂ) =
      ((Finset.univ.filter fun q => idx q = i).card : ℂ) := by
    intro i
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p', hp', j', hj', hq'⟩
      apply hdisj (idx q) i ((p')⁻¹ * p q) ((B.parabolic E).mul_mem ((B.parabolic E).inv_mem hp')
        (hp q)) (j q * (j')⁻¹) (J.mul_mem (hj q) (J.inv_mem hj'))
      have h1 := hq q
      rw [hq'] at h1
      calc r i = (p')⁻¹ * (p' * r i * j') * (j')⁻¹ := by group
        _ = (p')⁻¹ * (p q * r (idx q) * j q) * (j')⁻¹ := by rw [h1]
        _ = (p')⁻¹ * p q * r (idx q) * (j q * (j')⁻¹) := by group
    · intro h
      exact ⟨p q, hp q, j q, hj q, h ▸ hq q⟩
  have hconst : ∀ i, ((General.conjugate J (r i)).relIndex ((standardMaximalCompact E n) ⊓ B.leviSubgroup E) : ℂ) =
      ((Finset.univ.filter fun q => idx q = i).card : ℂ) * (vol i : ℂ) := by
    intro i
    rw [← hfib i]
    have h := ncard_mul_standardRadicalHaar_real E B J hJ hJK (hrK i) (hcl i)
    exact_mod_cast h.symm
  simp_rw [hconst]
  rw [Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ idx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmes' : ((standardCompactHaar E n).real (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) * c = 1 := by
    rw [hc]; exact_mod_cast hmes
  rw [Finset.sum_congr rfl (g := fun _ =>
      ((standardCompactHaar E n).real (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) * ((c * (vol i : ℂ)) * D (ψ i)))
      (fun q hq => by rw [(Finset.mem_filter.mp hq).2]), Finset.sum_const, nsmul_eq_mul]
  calc _ = ((standardCompactHaar E n).real (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) * c *
        ((Finset.univ.filter fun q => idx q = i).card * (vol i : ℂ) * D (ψ i)) := by ring
    _ = _ := by rw [hmes', one_mul]

end Abstract

section Parahoric

open ValuativeRel Langlands.BushnellKutzko.SplitTypeJacquet DiagonalChainCoset

variable {F : Type uE} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

/-- The integral lift of the inverse of a residue permutation matrix is the inverse of the
permutation matrix over `F`. -/
theorem lift_permutation_inv (w : Equiv.Perm (Fin (m + 1))) :
    ((IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w)⁻¹ : GeneralLinear (m + 1) F)) =
      (permutation (m + 1) F w)⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [IntegralReduction.lift_apply, permutation_inv, permutation_inv, permutation_entry,
    permutation_entry]
  split_ifs
  · simp [IntegralReduction.residueSection_one]
  · simp [IntegralReduction.residueSection_zero]

/-- Conjugating the rotation coset `ζ^{ν s} J0 F (blkOf C)` by the permutation matrix of `w⁻¹`
gives the coordinate chain coset of the jumps of `C` pulled back by `w`. -/
theorem mem_permutation_rotationCoset_iff (C : BlockShape (m + 1)) {s t : ℕ} (hs : s ≤ m + 1)
    (hper : IsShiftPeriodic C s t) (ν : ℤ) (w : Equiv.Perm (Fin (m + 1)))
    (x : GeneralLinear (m + 1) F) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * ((permutation (m + 1) F w)⁻¹)⁻¹ * x *
        (permutation (m + 1) F w)⁻¹ ∈ J0 F (blkOf C) ↔
      x ∈ chainCoset hϖ C.length (compositionJumps C ∘ w) (ν * t) := by
  rw [inv_inv, show (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * permutation (m + 1) F w * x *
      (permutation (m + 1) F w)⁻¹ = (iwahoriRotation hϖ m ^ (ν * s))⁻¹ *
        (permutation (m + 1) F w * x * (permutation (m + 1) F w)⁻¹) by group,
    rotation_inv_mul_mem_J0_iff hϖ C hs hper ν, permutation_conj_mem_chainCoset_iff]

/-- Conjugating `J0 F (blkOf C)` by the permutation matrix of `w⁻¹` gives the coordinate chain
coset, with shift `0`, of the jumps of `C` pulled back by `w`. -/
theorem mem_conjugate_permutation_iff (C : BlockShape (m + 1)) (w : Equiv.Perm (Fin (m + 1)))
    (x : GeneralLinear (m + 1) F) :
    x ∈ General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w)⁻¹ ↔
      x ∈ chainCoset hϖ C.length (compositionJumps C ∘ w) 0 := by
  rw [General.mem_conjugate, inv_inv, mem_J0_iff hϖ C, permutation_conj_mem_chainCoset_iff]

variable [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

open Classical in
/-- **The constant term of a parahoric rotation coset.** Let `C` be shift-periodic with
translation `s` and block shift `t`, so that `ζ^{ν s}` normalizes `I_C = J0 F (blkOf C)`, and let
`φ = [K : I_C] 1_{ζ^{ν s} I_C}`. For a linear form `D` on the Levi of `P(B)` invariant under
conjugation by `L ∩ K`,
`D(φ^P) = ∑_w [L ∩ K : L ∩ w̃ I_C w̃⁻¹] D(ψ_w)`, the sum over the minimal representatives `w` of
`MinimalRepresentatives B C` with `w̃` the permutation matrix of `w⁻¹`, where
`ψ_w(ℓ) = δ_P(ℓ)^{1/2}` if `ℓ` lies in the coordinate chain coset of the jumps of `C` pulled back
by `w` with shift `ν t`, and `0` otherwise. -/
theorem distribution_constantTerm_rotationCoset (B C : BlockShape (m + 1)) {s t : ℕ}
    (hs : s ≤ m + 1) (hper : IsShiftPeriodic C s t) (ν : ℤ)
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf C) then
      (((J0 F (blkOf C)).subgroupOf (standardMaximalCompact F (m + 1))).index : ℂ) else 0)
    (ψ : MinimalRepresentatives B C → SchwartzBruhat (B.Levi F))
    (hψ : ∀ w ℓ, ψ w ℓ = if B.leviEmbedding F ℓ ∈
        chainCoset hϖ C.length (compositionJumps C ∘ w.val) (ν * t) then
      ((LocalFieldData.ofInstances F).leviHalfModulus B ℓ : ℂ) else 0)
    (D : Distribution (B.Levi F))
    (hD : ∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) :
    D (normalizedParabolicConstantTerm F B φ) =
      ∑ w, ((General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w.val)⁻¹).relIndex
        (standardMaximalCompact F (m + 1) ⊓ B.leviSubgroup F) : ℂ) * D (ψ w) := by
  classical
  have hJ : IsOpen (J0 F (blkOf C) : Set (GeneralLinear (m + 1) F)) :=
    SubfieldOrbitalDescent.isOpen_J0 hϖ C
  have hKK : ∀ g, g ∈ Kint F m → g ∈ standardMaximalCompact F (m + 1) := fun g hg => by
    rw [mem_Kint_iff] at hg
    rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
    exact ⟨fun a b => (Valuation.mem_integer_iff _ _).mpr (hg.1 a b),
      fun a b => (Valuation.mem_integer_iff _ _).mpr (hg.2 a b)⟩
  have hJK : J0 F (blkOf C) ≤ standardMaximalCompact F (m + 1) :=
    fun g hg => hKK g (J0_le_Kint (blkOf C) hg)
  have hbij := parabolicParahoricRepresentative_bijective F m B C
  have hrw : ∀ w : MinimalRepresentatives B C,
      ((IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹ :
        GeneralLinear (m + 1) F)) = (permutation (m + 1) F w.val)⁻¹ :=
    fun w => lift_permutation_inv w.val
  have hzJ : ∀ j ∈ J0 F (blkOf C), ∀ x, (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * (j⁻¹ * x * j) ∈
      J0 F (blkOf C) ↔ (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf C) :=
    fun j hj x => ParahoricRotationCoset.conj_mem_coset_iff hϖ C hs hper ν hj x
  have hrK : ∀ w : MinimalRepresentatives B C,
      (permutation (m + 1) F w.val)⁻¹ ∈ standardMaximalCompact F (m + 1) := by
    intro w
    rw [← hrw w]
    exact hKK _ (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹).2
  have hcover : ∀ k ∈ standardMaximalCompact F (m + 1), ∃ w : MinimalRepresentatives B C,
      ∃ p ∈ B.parabolic F, ∃ j ∈ J0 F (blkOf C), k = p * (permutation (m + 1) F w.val)⁻¹ * j := by
    intro k _
    obtain ⟨w, hw⟩ := hbij.2 (DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C)) k)
    obtain ⟨p, hp, j, hj, hkj⟩ := DoubleCoset.eq.mp hw
    refine ⟨w, p, hp, j, hj, ?_⟩
    rw [hkj, ← hrw w]
  have hdisj : ∀ w w' : MinimalRepresentatives B C, ∀ p ∈ B.parabolic F, ∀ j ∈ J0 F (blkOf C),
      (permutation (m + 1) F w'.val)⁻¹ = p * (permutation (m + 1) F w.val)⁻¹ * j → w = w' := by
    intro w w' p hp j hj h
    apply hbij.1
    change DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C))
        ((IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹ :
          GeneralLinear (m + 1) F)) =
      DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C))
        ((IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w'.val)⁻¹ :
          GeneralLinear (m + 1) F))
    rw [hrw, hrw]
    exact DoubleCoset.eq.mpr ⟨p, hp, j, hj, h⟩
  have hcl : ∀ w : MinimalRepresentatives B C, BlockDiagonalClosed B
      (General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w.val)⁻¹ :
        Set (GeneralLinear (m + 1) F)) := by
    intro w
    have hset : (General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w.val)⁻¹ :
        Set (GeneralLinear (m + 1) F)) =
        chainCoset hϖ C.length (compositionJumps C ∘ w.val) 0 := by
      ext x
      exact mem_conjugate_permutation_iff hϖ C w.val x
    rw [hset]
    exact blockDiagonalClosed_chainCoset hϖ _ _ _ B
  have hS : ∀ w : MinimalRepresentatives B C, BlockDiagonalClosed B
      {x : GeneralLinear (m + 1) F | (iwahoriRotation hϖ m ^ (ν * s))⁻¹ *
        ((permutation (m + 1) F w.val)⁻¹)⁻¹ * x * (permutation (m + 1) F w.val)⁻¹ ∈
          J0 F (blkOf C)} := by
    intro w
    have hset : {x : GeneralLinear (m + 1) F | (iwahoriRotation hϖ m ^ (ν * s))⁻¹ *
        ((permutation (m + 1) F w.val)⁻¹)⁻¹ * x * (permutation (m + 1) F w.val)⁻¹ ∈
          J0 F (blkOf C)} = chainCoset hϖ C.length (compositionJumps C ∘ w.val) (ν * t) := by
      ext x
      exact mem_permutation_rotationCoset_iff hϖ C hs hper ν w.val x
    rw [hset]
    exact blockDiagonalClosed_chainCoset hϖ _ _ _ B
  have hψ' : ∀ (w : MinimalRepresentatives B C) (ℓ : B.Levi F), ψ w ℓ =
      if (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * ((permutation (m + 1) F w.val)⁻¹)⁻¹ *
          B.leviEmbedding F ℓ * (permutation (m + 1) F w.val)⁻¹ ∈ J0 F (blkOf C) then
        ((LocalFieldData.ofInstances F).leviHalfModulus B ℓ : ℂ) else 0 := by
    intro w ℓ
    rw [hψ]
    exact if_congr (mem_permutation_rotationCoset_iff hϖ C hs hper ν w.val _).symm rfl rfl
  have key := distribution_constantTerm_eq_sum_relIndex F B (J0 F (blkOf C)) hJ hJK
    (iwahoriRotation hϖ m ^ (ν * s)) hzJ φ hφ
    (fun w : MinimalRepresentatives B C => (permutation (m + 1) F w.val)⁻¹)
    hrK hcover hdisj hcl hS ψ hψ' D hD
  convert key using 1

end Parahoric


end RotationCosetConstantTerm

open RotationCosetConstantTerm DiagonalChainCoset ValuativeRel
  Langlands.BushnellKutzko.SplitTypeJacquet

universe u

open Classical in
/-- **Constant terms of parahoric rotation cosets as sums over double cosets** (formula (1) and
the constants of formula (5) in the proof of Waldspurger's lemma IV 3 (i)). Let `E` be a
nonarchimedean local field, `K = GL_n(𝒪_E)` with its Haar probability measure, `P = L U` the
standard parabolic subgroup of a block shape `B`, with the Haar measure on `U` giving `U ∩ K`
volume one, and `δ_P^{1/2}` the half modulus.

1. For an open subgroup `J`, `mes(J ∩ K) [K : J ∩ K] = 1`.
2. Let `J ≤ K` be open, let `z` satisfy `z⁻¹ j⁻¹ x j ∈ J ↔ z⁻¹ x ∈ J` for `j ∈ J`, and let `φ`
   be `[K : J]` times the indicator of `zJ`. Let `r_i ∈ K` (`i` in a finite type) be
   representatives of distinct double cosets `P r_i J` covering `K`, such that `r_i J r_i⁻¹` and
   `{x | z⁻¹ r_i⁻¹ x r_i ∈ J}` are closed under block-diagonal parts. Let
   `ψ_i(ℓ) = δ_P(ℓ)^{1/2}` if `z⁻¹ r_i⁻¹ ℓ r_i ∈ J` and `0` otherwise. Then for every linear form
   `D` on test functions on the Levi invariant under conjugation by `L ∩ K`,
   `D(φ^P) = ∑_i [L ∩ K : L ∩ r_i J r_i⁻¹] D(ψ_i)`.
3. Let `ϖ` be a uniformizer, `ζ` the Iwahori rotation of `GL_{m+1}(E)`, and `C` a block shape of
   `m + 1` that is shift-periodic with translation `s ≤ m + 1` and block shift `t`. Let `φ` be
   `[K : I_C]` times the indicator of `ζ^{ν s} I_C`, `I_C = J0 E (blkOf C)`. For the minimal
   representatives `w` of `MinimalRepresentatives B C`, let `ψ_w(ℓ) = δ_P(ℓ)^{1/2}` if `ℓ` lies in
   the coordinate chain coset with jumps `compositionJumps C ∘ w` and shift `ν t`, and `0`
   otherwise. Then for every `D` as in 2,
   `D(φ^P) = ∑_w [L ∩ K : L ∩ P_w⁻¹ I_C P_w] D(ψ_w)`, with `P_w` the permutation matrix of `w`. -/
def RotationCosetConstantTermStatement : Prop :=
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E],
    (∀ (n : ℕ) [MeasurableSpace (standardMaximalCompact E n)]
      [BorelSpace (standardMaximalCompact E n)] (J : Subgroup (GeneralLinear n E)),
      IsOpen (J : Set (GeneralLinear n E)) →
        (standardCompactHaar E n).real
            (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) *
          ((J.subgroupOf (standardMaximalCompact E n)).index : ℝ) = 1) ∧
    (∀ (n : ℕ) (B : BlockShape n) [MeasurableSpace (B.unipotentRadical E)]
      [BorelSpace (B.unipotentRadical E)] [MeasurableSpace (standardMaximalCompact E n)]
      [BorelSpace (standardMaximalCompact E n)] (J : Subgroup (GeneralLinear n E)),
      IsOpen (J : Set (GeneralLinear n E)) → J ≤ standardMaximalCompact E n →
      ∀ (z : GeneralLinear n E), (∀ j ∈ J, ∀ x, z⁻¹ * (j⁻¹ * x * j) ∈ J ↔ z⁻¹ * x ∈ J) →
      ∀ (φ : SchwartzBruhat (GeneralLinear n E)),
        (∀ x, φ x = if z⁻¹ * x ∈ J then
          ((J.subgroupOf (standardMaximalCompact E n)).index : ℂ) else 0) →
      ∀ (ι : Type u) [Fintype ι] (r : ι → GeneralLinear n E),
        (∀ i, r i ∈ standardMaximalCompact E n) →
        (∀ k ∈ standardMaximalCompact E n, ∃ i, ∃ p ∈ B.parabolic E, ∃ j ∈ J, k = p * r i * j) →
        (∀ i i', ∀ p ∈ B.parabolic E, ∀ j ∈ J, r i' = p * r i * j → i = i') →
        (∀ i, BlockDiagonalClosed B (General.conjugate J (r i) : Set (GeneralLinear n E))) →
        (∀ i, BlockDiagonalClosed B {x : GeneralLinear n E | z⁻¹ * (r i)⁻¹ * x * r i ∈ J}) →
      ∀ (ψ : ι → SchwartzBruhat (B.Levi E)),
        (∀ i ℓ, ψ i ℓ = if z⁻¹ * (r i)⁻¹ * B.leviEmbedding E ℓ * r i ∈ J then
          ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) else 0) →
      ∀ (D : Distribution (B.Levi E)),
        (∀ l : B.Levi E, B.leviEmbedding E l ∈ standardMaximalCompact E n →
          ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
        D (normalizedParabolicConstantTerm E B φ) =
          ∑ i, ((General.conjugate J (r i)).relIndex
            (standardMaximalCompact E n ⊓ B.leviSubgroup E) : ℂ) * D (ψ i)) ∧
    ∀ {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ) (m : ℕ) (B C : BlockShape (m + 1)) (s t : ℕ),
      s ≤ m + 1 → IsShiftPeriodic C s t → ∀ (ν : ℤ)
      [MeasurableSpace (standardMaximalCompact E (m + 1))]
      [BorelSpace (standardMaximalCompact E (m + 1))]
      [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]
      (φ : SchwartzBruhat (GeneralLinear (m + 1) E)),
        (∀ x, φ x = if (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 E (blkOf C) then
          (((J0 E (blkOf C)).subgroupOf (standardMaximalCompact E (m + 1))).index : ℂ) else 0) →
      ∀ (ψ : MinimalRepresentatives B C → SchwartzBruhat (B.Levi E)),
        (∀ w ℓ, ψ w ℓ = if B.leviEmbedding E ℓ ∈
            chainCoset hϖ C.length (compositionJumps C ∘ w.val) (ν * t) then
          ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) else 0) →
      ∀ (D : Distribution (B.Levi E)),
        (∀ l : B.Levi E, B.leviEmbedding E l ∈ standardMaximalCompact E (m + 1) →
          ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
        D (normalizedParabolicConstantTerm E B φ) =
          ∑ w, ((General.conjugate (J0 E (blkOf C)) (permutation (m + 1) E w.val)⁻¹).relIndex
            (standardMaximalCompact E (m + 1) ⊓ B.leviSubgroup E) : ℂ) * D (ψ w)

theorem rotationCosetConstantTerm : RotationCosetConstantTermStatement.{u} := by
  intro E _ _ _ _
  refine ⟨fun n _ _ J hJ => standardCompactHaar_real_mul_index E J hJ, ?_, ?_⟩
  · intro n B _ _ _ _ J hJ hJK z hzJ φ hφ ι _ r hrK hcover hdisj hcl hS ψ hψ D hD
    exact distribution_constantTerm_eq_sum_relIndex E B J hJ hJK z hzJ φ hφ r hrK hcover hdisj
      hcl hS ψ hψ D hD
  · intro ϖ hϖ m B C s t hs hper ν _ _ _ _ φ hφ ψ hψ D hD
    exact distribution_constantTerm_rotationCoset hϖ B C hs hper ν φ hφ ψ hψ D hD


end Langlands.BaseChange
