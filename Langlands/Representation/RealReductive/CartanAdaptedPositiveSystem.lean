import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Positive systems adapted to the split part of a θ-stable Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {α : 𝔥 →ₗ[ℝ] ℂ}

/-- Every element of a θ-stable Cartan splits into compact and split parts in
the same Cartan subalgebra. -/
theorem exists_cartan_compact_add_split (h𝔥 : R.IsThetaStableCartan 𝔥) (Y : 𝔥) :
    ∃ K A : 𝔥, (K : R.lieAlgebra) ∈ R.realKAlgebra ∧ (A : R.lieAlgebra) ∈ R.pSpace ∧
      K + A = Y := by
  let D : 𝔥 := ⟨R.daggerLie Y, daggerLie_mem_of_isThetaStableCartan h𝔥 Y Y.2⟩
  let K := (2 : ℝ)⁻¹ • (Y - D)
  let A := (2 : ℝ)⁻¹ • (Y + D)
  have hD : R.daggerLie (D : R.lieAlgebra) = (Y : R.lieAlgebra) :=
    R.daggerLie_daggerLie Y
  refine ⟨K, A, ?_, ?_, ?_⟩
  · rw [R.mem_realKAlgebra]
    have h : R.daggerLie (K : R.lieAlgebra) = -(K : R.lieAlgebra) := by
      change R.daggerLie ((2 : ℝ)⁻¹ • ((Y : R.lieAlgebra) - (D : R.lieAlgebra))) = _
      rw [map_smul, map_sub, hD]
      change (2 : ℝ)⁻¹ • ((D : R.lieAlgebra) - (Y : R.lieAlgebra)) =
        -((2 : ℝ)⁻¹ • ((Y : R.lieAlgebra) - (D : R.lieAlgebra)))
      rw [← smul_neg, neg_sub]
    exact congrArg Subtype.val h
  · rw [R.mem_pSpace]
    have h : R.daggerLie (A : R.lieAlgebra) = (A : R.lieAlgebra) := by
      change R.daggerLie ((2 : ℝ)⁻¹ • ((Y : R.lieAlgebra) + (D : R.lieAlgebra))) = _
      rw [map_smul, map_add, hD]
      change (2 : ℝ)⁻¹ • ((D : R.lieAlgebra) + (Y : R.lieAlgebra)) =
        (2 : ℝ)⁻¹ • ((Y : R.lieAlgebra) + (D : R.lieAlgebra))
      rw [add_comm]
    exact congrArg Subtype.val h
  · dsimp [K, A]
    rw [← smul_add, show Y - D + (Y + D) = (2 : ℝ) • Y by rw [two_smul]; abel, smul_smul]
    norm_num

private theorem cartanRoot_conj_dagger (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsCartanRoot 𝔥 α) (Y : 𝔥) :
    starRingEnd ℂ (α ⟨R.daggerLie Y, daggerLie_mem_of_isThetaStableCartan h𝔥 Y Y.2⟩) = α Y := by
  have hd := daggerLie_mem_of_isThetaStableCartan h𝔥
  obtain ⟨Z, hZ, hZ0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.2
  have he := add_eq_zero_of_complexTraceForm_ne_zero hZ
    (complexDagger_mem_cartanRootSpace hd hZ) (R.complexTraceForm_complexDagger_ne_zero hZ0)
  have h := LinearMap.congr_fun he Y
  change α Y - starRingEnd ℂ (α ⟨R.daggerLie Y, hd Y Y.2⟩) = 0 at h
  exact (sub_eq_zero.mp h).symm

/-- Cartan roots have purely imaginary values on the compact part. -/
theorem cartanRoot_re_eq_zero_of_mem_realKAlgebra (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsCartanRoot 𝔥 α) (K : 𝔥) (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra) :
    (α K).re = 0 := by
  have h := cartanRoot_conj_dagger h𝔥 hα K
  have he : (⟨R.daggerLie K, daggerLie_mem_of_isThetaStableCartan h𝔥 K K.2⟩ : 𝔥) = -K :=
    Subtype.ext (Subtype.ext (R.mem_realKAlgebra.mp hK))
  rw [he, map_neg, map_neg] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- Cartan roots have real values on the split part. -/
theorem cartanRoot_im_eq_zero_of_mem_pSpace (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsCartanRoot 𝔥 α) (A : 𝔥) (hA : (A : R.lieAlgebra) ∈ R.pSpace) :
    (α A).im = 0 := by
  have h := cartanRoot_conj_dagger h𝔥 hα A
  have he : (⟨R.daggerLie A, daggerLie_mem_of_isThetaStableCartan h𝔥 A A.2⟩ : 𝔥) = A :=
    Subtype.ext (Subtype.ext (R.mem_pSpace.mp hA))
  rw [he] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- One split vector is nonzero under the real part of every nonimaginary root. -/
theorem exists_cartan_splitRegular (h𝔥 : R.IsThetaStableCartan 𝔥) :
    ∃ A : 𝔥, (A : R.lieAlgebra) ∈ R.pSpace ∧
      ∀ α, R.IsCartanRoot 𝔥 α → ¬ R.IsImaginaryCartanRoot 𝔥 α → (α A).re ≠ 0 := by
  let I := {α : 𝔥 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α}
  let : Finite I := ((finite_cartanRoots h𝔥.1).subset (fun _ h => h.1) : I.Finite).to_subtype
  let V := R.pSpace.comap 𝔥.toSubmodule.subtype
  let a (α : I) := Complex.reLm.comp α.val
  have hne (α : I) : ∃ X ∈ V, a α X ≠ 0 := by
    obtain ⟨Y, hY⟩ : ∃ Y : 𝔥, (α.val Y).re ≠ 0 := by
      by_contra! h
      exact α.2.2 ⟨α.2.1, h⟩
    obtain ⟨K, A, hK, hA, rfl⟩ := exists_cartan_compact_add_split h𝔥 Y
    refine ⟨A, hA, ?_⟩
    rw [map_add, Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra h𝔥 α.2.1 K hK,
      zero_add] at hY
    exact hY
  obtain ⟨A, hA, hReg⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V a hne
  exact ⟨A, hA, fun α hr hi => hReg ⟨α, hr, hi⟩⟩

/-- A split-regular vector determines the nonimaginary positive roots while
allowing the imaginary positive system to be prescribed. -/
theorem exists_adapted_cartanPositiveSystem {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P) (A : 𝔥)
    (hReg : ∀ α, R.IsCartanRoot 𝔥 α → ¬ R.IsImaginaryCartanRoot 𝔥 α → (α A).re ≠ 0) :
    ∃ Q : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Q ∧
      Q.filter (R.IsImaginaryCartanRoot 𝔥) = P.filter (R.IsImaginaryCartanRoot 𝔥) ∧
      ∀ α ∈ Q, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α A).re := by
  let imag := R.IsImaginaryCartanRoot 𝔥
  let Q := P.filter imag ∪ (finite_cartanRoots h𝔥.1).toFinset.filter (fun α => 0 < (α A).re)
  have hMem (α : 𝔥 →ₗ[ℝ] ℂ) : α ∈ Q ↔ (α ∈ P ∧ imag α) ∨
      (R.IsCartanRoot 𝔥 α ∧ 0 < (α A).re) := by
    simp [Q]
  have hRoot {α} (ha : α ∈ Q) : R.IsCartanRoot 𝔥 α := by
    rcases (hMem α).mp ha with hi | hr
    · exact hi.2.1
    · exact hr.1
  have hImag {α} (ha : α ∈ Q) (hi : imag α) : α ∈ P :=
    ((hMem α).mp ha).elim And.left (fun h => (h.2.ne' (hi.2 A)).elim)
  have hPos {α} (ha : α ∈ Q) (hi : ¬ imag α) : 0 < (α A).re :=
    ((hMem α).mp ha).elim (fun h => (hi h.2).elim) And.right
  have hNonneg {α} (ha : α ∈ Q) : 0 ≤ (α A).re :=
    ((hMem α).mp ha).elim (fun h => (h.2.2 A).symm.le) (fun h => h.2.le)
  refine ⟨Q, ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hs => ?_⟩, ?_, fun _ => hPos⟩
  · constructor
    · intro hr
      have hNeg : R.IsCartanRoot 𝔥 (-α) := (hP.1 _).mpr (by simpa [or_comm] using (hP.1 α).mp hr)
      by_cases hi : imag α
      · rcases (hP.1 α).mp hr with ha | hn
        · exact Or.inl ((hMem α).mpr (Or.inl ⟨ha, hi⟩))
        · exact Or.inr ((hMem (-α)).mpr (Or.inl ⟨hn,
            ⟨hNeg, fun Y => by
              simpa only [LinearMap.neg_apply, Complex.neg_re, neg_eq_zero] using hi.2 Y⟩⟩))
      · rcases lt_or_gt_of_ne (hReg α hr hi) with hn | hp
        · exact Or.inr ((hMem (-α)).mpr (Or.inr ⟨hNeg, by simpa using hn⟩))
        · exact Or.inl ((hMem α).mpr (Or.inr ⟨hr, hp⟩))
    · rintro (ha | hn)
      · exact hRoot ha
      · exact (hP.1 α).mpr (by simpa [or_comm] using (hP.1 (-α)).mp (hRoot hn))
  · by_cases hi : imag α
    · exact hP.2.1 α (hImag ha hi)
        (hImag hn ((hP.isImaginaryCartanRoot_neg_iff (hImag ha hi)).mpr hi))
    · have hp := hPos ha hi
      have hn' := hNonneg hn
      simp only [LinearMap.neg_apply, Complex.neg_re] at hn'
      linarith
  · by_cases hi : imag α ∧ imag β
    · have hSum : imag (α + β) := ⟨hs, fun Y => by
        rw [LinearMap.add_apply, Complex.add_re, hi.1.2 Y, hi.2.2 Y, add_zero]⟩
      exact (hMem _).mpr (Or.inl ⟨hP.2.2 α (hImag ha hi.1) β (hImag hb hi.2) hs, hSum⟩)
    · refine (hMem _).mpr (Or.inr ⟨hs, ?_⟩)
      rw [LinearMap.add_apply, Complex.add_re]
      by_cases hia : imag α
      · exact add_pos_of_nonneg_of_pos (hNonneg ha) (hPos hb (fun hib => hi ⟨hia, hib⟩))
      · exact add_pos_of_pos_of_nonneg (hPos ha hia) (hNonneg hb)
  · ext α
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hImag h.1 h.2, h.2⟩, fun h => ⟨(hMem α).mpr (Or.inl h), h.2⟩⟩

end Langlands.RealReductive.RealReductiveGroup
