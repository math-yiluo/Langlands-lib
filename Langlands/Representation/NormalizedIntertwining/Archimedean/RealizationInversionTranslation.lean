import Langlands.Group.GL.UpperUnipotentFactorizationProof
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Group.GL.PermutationConjugateUnipotent

/-! # Right translation on the inversion quotient -/

noncomputable section

open MeasureTheory

namespace Langlands.GeneralLinear

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  {N : ℕ}

private def entryGap (ij : UpperEntryPair N) : ℕ :=
  ij.val.2.val - ij.val.1.val

private def entryCross (u v : upperUnipotent N F) (ij : UpperEntryPair N) : F :=
  ∑ k : {k : Fin N // ij.val.1 < k ∧ k < ij.val.2},
    upperEntryCoordinates N u ⟨(ij.val.1, k), k.2.1⟩ *
      upperEntryCoordinates N v ⟨(k, ij.val.2), k.2.2⟩

private theorem entryMul (u v : upperUnipotent N F) (ij : UpperEntryPair N) :
    upperEntryCoordinates N (u * v) ij =
      upperEntryCoordinates N u ij + upperEntryCoordinates N v ij + entryCross u v ij :=
  upperEntryCoordinates_mul u v ij

private theorem entryCross_eq {u₁ u₂ v₁ v₂ : upperUnipotent N F} (ij : UpperEntryPair N)
    (hu : ∀ kl, entryGap kl < entryGap ij →
      upperEntryCoordinates N u₁ kl = upperEntryCoordinates N u₂ kl)
    (hv : ∀ kl, entryGap kl < entryGap ij →
      upperEntryCoordinates N v₁ kl = upperEntryCoordinates N v₂ kl) :
    entryCross u₁ v₁ ij = entryCross u₂ v₂ ij := by
  apply Finset.sum_congr rfl
  intro k _
  have hik : ij.val.1.val < k.val.val := k.2.1
  have hkj : k.val.val < ij.val.2.val := k.2.2
  rw [hu ⟨(ij.val.1, k), k.2.1⟩ (by dsimp [entryGap]; omega),
    hv ⟨(k, ij.val.2), k.2.2⟩ (by dsimp [entryGap]; omega)]

variable [T2Space F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Right multiplication by an upper unipotent element, followed by taking the inversion
factor, preserves additive product measure in inversion coordinates. -/
theorem exists_measurePreserving_inversionCoordinates_rightFactor (μ : Measure F)
    [SigmaFinite μ] [μ.IsAddLeftInvariant] (τ : Equiv.Perm (Fin N))
    (r : upperUnipotent N F) :
    ∃ Y : (InversionRoot τ → F) → (InversionRoot τ → F),
      MeasurePreserving Y (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧
      ∀ X, ∃ p : permutationUnipotentPlus N F τ⁻¹,
        ((inversionCoordinates τ).symm X).val * r.val =
          p.val * ((inversionCoordinates τ).symm (Y X)).val := by
  obtain ⟨e, he⟩ := upperUnipotentFactorization F N τ⁻¹
  let c := inversionCoordinates (F := F) τ
  let n (X : InversionRoot τ → F) : upperUnipotent N F :=
    ⟨(c.symm X).val, inversionUnipotent_le_upperUnipotent τ (c.symm X).2⟩
  let p (X : InversionRoot τ → F) : upperUnipotent N F :=
    ⟨(e.symm (n X * r)).1.val,
      permutationUnipotentPlus_le_upperUnipotent N F τ⁻¹ (e.symm (n X * r)).1.2⟩
  let Y (X : InversionRoot τ → F) : InversionRoot τ → F := c (e.symm (n X * r)).2
  have hn : Continuous n := c.symm.continuous.subtype_val.subtype_mk _
  have hY : Continuous Y :=
    c.continuous.comp (continuous_snd.comp (e.symm.continuous.comp (hn.mul continuous_const)))
  have hfac (X) : n X * r = p X * n (Y X) := by
    apply Subtype.ext
    have h := he (e.symm (n X * r))
    rw [e.apply_symm_apply] at h
    simpa [p, n, Y] using h
  have hpZero (X) (ij : UpperEntryPair N) (hij : IsInversionRoot τ ij.val) :
      upperEntryCoordinates N (p X) ij = 0 := by
    rw [upperEntryCoordinates_apply]
    exact ((mem_permutationUnipotentPlus_iff_entries N F τ⁻¹ _).mp
      (e.symm (n X * r)).1.2).2 _ _ hij.2
  have hnEntry (X) (ij : UpperEntryPair N) :
      upperEntryCoordinates N (n X) ij = inversionRootExtension τ X ij :=
    upperEntryCoordinates_inversionCoordinates_symm τ X ij
  refine ⟨Y, ?_, fun X => ⟨(e.symm (n X * r)).1, congrArg Subtype.val (hfac X)⟩⟩
  let f (X : InversionRoot τ → F) := Y X - X
  have hf : Continuous f := hY.sub continuous_id
  have hdep (ij : InversionRoot τ) (X₁ X₂ : InversionRoot τ → F)
      (hX : ∀ kl, inversionRootGap kl < inversionRootGap ij → X₁ kl = X₂ kl) :
      f X₁ ij = f X₂ ij := by
    let j : UpperEntryPair N := ⟨ij.val, ij.2.1⟩
    have hbelow (kl : UpperEntryPair N) (hkl : entryGap kl < entryGap j) :
        upperEntryCoordinates N (n X₁) kl = upperEntryCoordinates N (n X₂) kl := by
      rw [hnEntry, hnEntry, inversionRootExtension, inversionRootExtension]
      split_ifs with h
      · exact hX ⟨kl.val, h⟩ hkl
      · rfl
    have hsum (X) (kl : UpperEntryPair N) := congrArg (fun u => upperEntryCoordinates N u kl) (hfac X)
    simp only [entryMul] at hsum
    have hparts (kl : UpperEntryPair N) (hkl : entryGap kl < entryGap j) :
        upperEntryCoordinates N (p X₁) kl = upperEntryCoordinates N (p X₂) kl ∧
        upperEntryCoordinates N (n (Y X₁)) kl = upperEntryCoordinates N (n (Y X₂)) kl := by
      induction h : entryGap kl using Nat.strong_induction_on generalizing kl with
      | _ d ih =>
        have hcross := entryCross_eq (u₁ := n X₁) (u₂ := n X₂) (v₁ := r) (v₂ := r) kl
          (fun ab hab => hbelow ab (hab.trans hkl)) (fun _ _ => rfl)
        have hcross' := entryCross_eq (u₁ := p X₁) (u₂ := p X₂)
          (v₁ := n (Y X₁)) (v₂ := n (Y X₂)) kl
          (fun ab hab => (ih _ (h ▸ hab) ab (hab.trans hkl) rfl).1)
          (fun ab hab => (ih _ (h ▸ hab) ab (hab.trans hkl) rfl).2)
        have h₁ := hsum X₁ kl
        have h₂ := hsum X₂ kl
        rw [hbelow kl hkl, hcross, hcross'] at h₁
        have hadd := add_right_cancel (h₁.symm.trans h₂)
        by_cases hinv : IsInversionRoot τ kl.val
        · rw [hpZero X₁ kl hinv, hpZero X₂ kl hinv, zero_add, zero_add] at hadd
          exact ⟨(hpZero X₁ kl hinv).trans (hpZero X₂ kl hinv).symm, hadd⟩
        · have hz (X) : upperEntryCoordinates N (n (Y X)) kl = 0 := by
            rw [hnEntry, inversionRootExtension, dite_eq_right hinv]
          rw [hz X₁, hz X₂, add_zero, add_zero] at hadd
          exact ⟨hadd, (hz X₁).trans (hz X₂).symm⟩
    have hcross := entryCross_eq (u₁ := n X₁) (u₂ := n X₂) (v₁ := r) (v₂ := r) j
      hbelow (fun _ _ => rfl)
    have hcross' := entryCross_eq (u₁ := p X₁) (u₂ := p X₂)
      (v₁ := n (Y X₁)) (v₂ := n (Y X₂)) j
      (fun kl hkl => (hparts kl hkl).1) (fun kl hkl => (hparts kl hkl).2)
    have h₁ := hsum X₁ j
    have h₂ := hsum X₂ j
    have hent (X) : upperEntryCoordinates N (n X) j = X ij := by
      rw [hnEntry, inversionRootExtension, dite_eq_left ij.2]
    rw [hent, hent, hpZero X₁ j ij.2, zero_add, hcross, hcross'] at h₁
    rw [hent, hent, hpZero X₂ j ij.2, zero_add] at h₂
    change Y X₁ ij - X₁ ij = Y X₂ ij - X₂ ij
    linear_combination h₂ - h₁
  have hpres := HarmonicAnalysis.finiteTriangularTranslation (InversionRoot τ) (fun _ => F)
    (fun _ => μ) inversionRootGap f hf.measurable hdep
  have hEq : (fun X ij => f X ij + X ij) = Y := by
    funext X ij
    exact sub_add_cancel _ _
  rwa [hEq] at hpres

end Langlands.GeneralLinear

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

private theorem inverseWeylConjEntry (a : Langlands.GeneralLinear N F) (i j : Fin N) :
    ((weylRepresentative F B σ)⁻¹ * a * weylRepresentative F B σ) i j =
      (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) i *
        a (B.blockPermutation σ⁻¹ i) (B.blockPermutation σ⁻¹ j) *
          (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) j := by
  let τ := B.blockPermutation σ⁻¹
  let S := titsSign F τ
  let P := permutation N F τ
  have he : (weylRepresentative F B σ)⁻¹ * a * weylRepresentative F B σ =
      S⁻¹ * (P⁻¹ * a * P) * S := by
    change (P * S)⁻¹ * a * (P * S) = _
    group
  rw [he]
  change (Matrix.diagonal (fun k => (-1 : F) ^ titsExponent τ k) *
    (P⁻¹ * a * P).val * Matrix.diagonal (fun k => (-1 : F) ^ titsExponent τ k)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ * ((permutation N F τ)⁻¹ * a * permutation N F τ) i j * _ = _
  rw [permutation_inv_conj_entry]

private theorem inverseWeylConj_mem_radical {a : Langlands.GeneralLinear N F}
    (ha : a ∈ permutationUnipotentPlus N F (B.blockPermutation σ⁻¹)⁻¹)
    (ha' : a ∈ (permutedShape B σ).unipotentSubgroup F) :
    (weylRepresentative F B σ)⁻¹ * a * weylRepresentative F B σ ∈ B.unipotentSubgroup F := by
  rw [mem_permutationUnipotentPlus_iff_entries] at ha
  rw [mem_unipotent_iff_blockIndex] at ha' ⊢
  refine ⟨?_, fun i j hij => ?_⟩
  · rw [mem_parabolic_iff_blockIndex]
    intro i j hji
    have hlt : j < i := lt_of_not_ge fun h => (not_le.mpr hji) (blockIndex_monotone B h)
    rw [inverseWeylConjEntry, ha.2 _ _ (by
      simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hlt), mul_zero, zero_mul]
  · have hblock (x : Fin N) :
        blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ x) = σ (blockIndex B x) :=
      CuspidalSupport.blockIndex_blockPermutation B σ⁻¹ x
    rw [inverseWeylConjEntry, ha'.2 _ _ (by rw [hblock, hblock, hij])]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, ← mul_pow]
      simp
    · rw [ite_eq_right ((B.blockPermutation σ⁻¹).injective.ne h), ite_eq_right h,
        mul_zero, zero_mul]

variable [MeasurableSpace F] [BorelSpace F]

/-- The unnormalized inversion integral of a scalar function, evaluated at a group element. -/
def inversionIntegral (μ : Measure F) (H : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) : ℂ :=
  ∫ x : InversionCoordinates B σ → F,
    H ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
      ∂(Measure.pi fun _ => μ)

/-- For a continuous function invariant under the source radical, its inversion integral is
invariant under the target radical. -/
theorem inversionIntegral_targetRadical_mul (μ : Measure F) [μ.IsAddHaarMeasure]
    {H : Langlands.GeneralLinear N F → ℂ} (hH : Continuous H)
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, H (u * g) = H g)
    {r : Langlands.GeneralLinear N F} (hr : r ∈ (permutedShape B σ).unipotentSubgroup F)
    (g : Langlands.GeneralLinear N F) :
    inversionIntegral B σ μ H (r * g) = inversionIntegral B σ μ H g := by
  let C := permutedShape B σ
  let τ := B.blockPermutation σ⁻¹
  let w := weylRepresentative F B σ
  let n (X : InversionRoot τ → F) := ((inversionCoordinates τ).symm X).val
  have hn (X : InversionRoot τ → F) : n X ∈ C.unipotentSubgroup F := by
    obtain ⟨x, rfl⟩ := (MeasurableEquiv.piCongrLeft (fun _ => F)
      (Unnormalized.inversionCoordinatesEquiv B σ)).surjective X
    change ((inversionCoordinates τ).symm _).val ∈ _
    rw [inversionRadical_piCongrLeft]
    exact ⟨⟨C.radicalMatrix F _, C.radicalMatrix_mem_parabolic F _⟩,
      C.radicalMatrix_mem_unipotentRadical F _, rfl⟩
  obtain ⟨Y, hY, hfac⟩ := exists_measurePreserving_inversionCoordinates_rightFactor μ τ
    ⟨r, C.unipotentSubgroup_le_upperUnipotent hr⟩
  let φ (X : InversionRoot τ → F) := H (w⁻¹ * n X * g)
  have hφ : Continuous φ := hH.comp
    ((continuous_const.mul (inversionCoordinates τ).symm.continuous.subtype_val).mul continuous_const)
  have hchange : (∫ X, φ (Y X) ∂(Measure.pi fun _ => μ)) =
      ∫ X, φ X ∂(Measure.pi fun _ => μ) := by
    calc
      _ = ∫ X, φ X ∂Measure.map Y (Measure.pi fun _ => μ) :=
        (integral_map hY.measurable.aemeasurable hφ.aestronglyMeasurable).symm
      _ = _ := by rw [hY.map_eq]
  simp only [inversionIntegral]
  rw [integral_inversionRadical B σ F μ (fun z => H (w⁻¹ * z * (r * g))),
    integral_inversionRadical B σ F μ (fun z => H (w⁻¹ * z * g))]
  change (∫ X, H (w⁻¹ * n X * (r * g)) ∂(Measure.pi fun _ => μ)) = _
  change _ = ∫ X, φ X ∂(Measure.pi fun _ => μ)
  rw [← hchange]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  obtain ⟨p, hp⟩ := hfac X
  change n X * r = p.val * n (Y X) at hp
  have hpC : p.val ∈ C.unipotentSubgroup F := by
    have he : p.val = (n X * r) * (n (Y X))⁻¹ := by rw [hp, mul_inv_cancel_right]
    rw [he]
    exact mul_mem (mul_mem (hn X) hr) (inv_mem (hn (Y X)))
  have he : w⁻¹ * n X * (r * g) = (w⁻¹ * p.val * w) * (w⁻¹ * n (Y X) * g) := by
    calc
      _ = w⁻¹ * (n X * r) * g := by simp only [mul_assoc]
      _ = _ := by rw [hp]; group
  change H (w⁻¹ * n X * (r * g)) = H (w⁻¹ * n (Y X) * g)
  rw [he, hU _ (inverseWeylConj_mem_radical B σ p.2 hpC)]

end Langlands.NormalizedIntertwining.Archimedean
