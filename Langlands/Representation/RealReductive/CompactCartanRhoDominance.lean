import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Strict dominance of the compact Cartan half sum -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- The finite set underlying a positive system of a compact Cartan. -/
def positiveRootsFinset (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    Finset (𝔱 →ₗ[ℝ] ℂ) :=
  ((compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    (fun _ h => IsPositiveSystem.isRoot R 𝔱 hΔ h)).toFinset

@[simp]
theorem mem_positiveRootsFinset (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {α : 𝔱 →ₗ[ℝ] ℂ} : α ∈ R.positiveRootsFinset h𝔱 hΔ ↔ α ∈ Δ :=
  Set.Finite.mem_toFinset _

/-- The sum over the finite positive system is twice its half sum. -/
theorem sum_positiveRootsFinset_eq_two_rho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∑ β ∈ R.positiveRootsFinset h𝔱 hΔ, β = 2 • rho Δ := by
  have hfinite : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => IsPositiveSystem.isRoot R 𝔱 hΔ h
  have hS : R.positiveRootsFinset h𝔱 hΔ = hfinite.toFinset := by
    ext β
    exact (R.mem_positiveRootsFinset h𝔱 hΔ).trans (Set.Finite.mem_toFinset _).symm
  rw [two_nsmul, rho, ← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul,
    finsum_mem_eq_finite_toFinset_sum _ hfinite, hS]

private theorem eq_zero_of_mem_zeroRootSpace_trace_orthogonal (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {Z : R.complexLieAlgebra} (hZ : Z ∈ R.cartanRootSpace 𝔱 0)
    (horth : ∀ Y : 𝔱, R.complexTraceForm Z ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) = 0) :
    Z = 0 := by
  obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔱 hZ
  have he (Y : 𝔱) : (R.lieAlgebraTraceForm U Y : ℂ) +
      (R.lieAlgebraTraceForm V Y : ℂ) * Complex.I = 0 := by
    simpa only [hUV, map_add, LinearMap.add_apply, complexTraceForm_tmul, mul_one,
      Complex.real_smul] using horth Y
  have hU : (U : R.lieAlgebra) = 0 := by
    refine R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 U.2 fun Y hY => ?_
    simpa [Complex.mul_re] using congrArg Complex.re (he ⟨Y, hY⟩)
  have hV : (V : R.lieAlgebra) = 0 := by
    refine R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 V.2 fun Y hY => ?_
    simpa [Complex.mul_im] using congrArg Complex.im (he ⟨Y, hY⟩)
  rw [hUV, hU, hV, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

private theorem lie_tmul_cartan_eq_zero (h𝔱 : R.IsCartanSubalgebra 𝔱) (X Y : 𝔱) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)⁆ = 0 := by
  let : IsLieAbelian 𝔱 := R.isLieAbelian_of_isCartanSubalgebra h𝔱
  rw [LieAlgebra.ExtendScalars.bracket_tmul, ← LieSubalgebra.coe_bracket,
    trivial_lie_zero 𝔱 𝔱 X Y]
  change (1 * 1 : ℂ) ⊗ₜ[ℝ] (0 : R.lieAlgebra) = 0
  rw [TensorProduct.tmul_zero]

/-- The embedded coroot of an imaginary root is a bracket of opposite root vectors. -/
theorem exists_bracket_eq_corootVector_of_isImaginaryCartanRoot
    (h𝔱 : R.IsThetaStableCartan 𝔱) {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔱 α) :
    ∃ E ∈ R.cartanRootSpace 𝔱 α, ∃ F ∈ R.cartanRootSpace 𝔱 (-α),
      ⁅E, F⁆ = (1 : ℂ) ⊗ₜ[ℝ] (R.corootVector 𝔱 α : R.lieAlgebra) := by
  obtain ⟨E, hE, hE0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  change E ∈ R.cartanRootSpace 𝔱 α at hE
  have hd (Y : R.lieAlgebra) (hY : Y ∈ 𝔱) : R.daggerLie Y ∈ 𝔱 := by
    have hθ : R.lieCartan Y ∈ 𝔱.toSubmodule.map R.lieCartan := ⟨Y, hY, rfl⟩
    rw [h𝔱.2] at hθ
    exact 𝔱.toSubmodule.neg_mem_iff.mp hθ
  let D := R.complexDagger E
  obtain ⟨hD, hED⟩ := complexDagger_mem_neg_and_ne_zero hd hE hE0
  let c := -Complex.I * R.complexTraceForm E D
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hED
  let H := R.corootVector 𝔱 α
  let Hc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra)
  have hHc : Hc ∈ R.cartanRootSpace 𝔱 0 := by
    apply (R.mem_cartanRootSpace 𝔱).mpr
    intro Y
    simp only [Hc, R.lie_tmul_cartan_eq_zero h𝔱.1, LinearMap.zero_apply, zero_smul]
  have hbr : ⁅E, D⁆ ∈ R.cartanRootSpace 𝔱 0 := by
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hE hD
  have hH := R.isCorootVector_corootVector 𝔱
    (R.exists_corootVector_of_isCartanSubalgebra 𝔱 h𝔱.1 α)
  have heq : ⁅E, D⁆ = c • Hc := by
    apply sub_eq_zero.mp
    apply R.eq_zero_of_mem_zeroRootSpace_trace_orthogonal h𝔱.1
      ((R.cartanRootSpace 𝔱 0).sub_mem hbr ((R.cartanRootSpace 𝔱 0).smul_mem c hHc))
    intro Y
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
    have hdual : -R.lieAlgebraTraceForm H Y = (α Y).im := by
      simpa only [R.lieAlgebraTraceForm_apply, regularTrace_apply, traceForm, H] using hH Y
    have himaginary : α Y = -(R.lieAlgebraTraceForm H Y : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [hα.2 Y]
        simp [Complex.mul_re]
      · simpa [Complex.mul_im] using hdual.symm
    change R.complexTraceForm (⁅E, D⁆ - c • Hc) Yc = 0
    rw [map_sub, LinearMap.sub_apply, R.complexTraceForm_comm ⁅E, D⁆ Yc,
      ← R.complexTraceForm_lie_cyclic Yc E D, (R.mem_cartanRootSpace 𝔱).mp hE Y]
    simp only [Hc, Yc, map_smul, LinearMap.smul_apply, complexTraceForm_tmul, mul_one,
      Complex.real_smul, smul_eq_mul, himaginary, c]
    ring
  refine ⟨E, hE, c⁻¹ • D, (R.cartanRootSpace 𝔱 (-α)).smul_mem _ hD, ?_⟩
  rw [lie_smul (R := ℂ) c⁻¹ E D, heq, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- On a compact Cartan, the embedded coroot is a bracket of opposite root vectors. -/
theorem exists_bracket_eq_corootVector (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    ∃ E ∈ R.cartanRootSpace 𝔱 α, ∃ F ∈ R.cartanRootSpace 𝔱 (-α),
      ⁅E, F⁆ = (1 : ℂ) ⊗ₜ[ℝ] (R.corootVector 𝔱 α : R.lieAlgebra) :=
  R.exists_bracket_eq_corootVector_of_isImaginaryCartanRoot h𝔱.isThetaStableCartan
    ⟨hα, (compactCartanRootNegation R 𝔱 h𝔱 α hα).1⟩

/-- Distinct weights for a Cartan subalgebra have independent root spaces. -/
theorem iSupIndep_cartanRootSpace (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    iSupIndep fun α : 𝔱 →ₗ[ℝ] ℂ => R.cartanRootSpace 𝔱 α := by
  let adCartan (X : 𝔱) :=
    LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  have hcomm (X Y : 𝔱) : Commute (adCartan X) (adCartan Y) := by
    apply sub_eq_zero.mp
    change ⁅LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)),
      LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))⁆ = 0
    rw [← LieHom.map_lie, R.lie_tmul_cartan_eq_zero h𝔱, map_zero]
  have hindep := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo adCartan
    (fun i j z => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) z)
  refine (hindep.comp (DFunLike.coe_injective (F := 𝔱 →ₗ[ℝ] ℂ))).mono fun α Z hZ => ?_
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro X
  apply Module.End.eigenspace_le_maxGenEigenspace
  exact Module.End.mem_eigenspace_iff.mpr ((R.mem_cartanRootSpace 𝔱).mp hZ X)

private theorem ad_mapsTo_biSup_cartanRootSpace {α : 𝔱 →ₗ[ℝ] ℂ}
    {E : R.complexLieAlgebra} (hE : E ∈ R.cartanRootSpace 𝔱 α) (S : Finset (𝔱 →ₗ[ℝ] ℂ))
    (hS : ∀ β ∈ S, R.cartanRootSpace 𝔱 (α + β) ≠ ⊥ → α + β ∈ S) :
    Set.MapsTo (LieAlgebra.ad ℂ R.complexLieAlgebra E)
      (⨆ β ∈ S, R.cartanRootSpace 𝔱 β : Submodule ℂ R.complexLieAlgebra)
      (⨆ β ∈ S, R.cartanRootSpace 𝔱 β : Submodule ℂ R.complexLieAlgebra) := by
  refine show (⨆ β ∈ S, R.cartanRootSpace 𝔱 β) ≤
      (⨆ β ∈ S, R.cartanRootSpace 𝔱 β).comap (LieAlgebra.ad ℂ R.complexLieAlgebra E)
    from iSup₂_le fun β hβ Y hY => ?_
  rw [Submodule.mem_comap, LieAlgebra.ad_apply]
  have hroot := R.lie_mem_cartanRootSpace_add hE hY
  by_cases h : R.cartanRootSpace 𝔱 (α + β) = ⊥
  · rw [h, Submodule.mem_bot] at hroot
    rw [hroot]
    exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun β (_ : β ∈ S) => R.cartanRootSpace 𝔱 β)
      (α + β) (hS β hβ h)) hroot

private theorem sum_roots_apply_eq_zero_of_ad_invariant (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (S : Finset (𝔱 →ₗ[ℝ] ℂ))
    (hroots : ∀ β ∈ S, R.IsRoot 𝔱 β)
    (hplus : ∀ β ∈ S, R.cartanRootSpace 𝔱 (α + β) ≠ ⊥ → α + β ∈ S)
    (hminus : ∀ β ∈ S, R.cartanRootSpace 𝔱 (-α + β) ≠ ⊥ → -α + β ∈ S) :
    ∑ β ∈ S, β (R.corootVector 𝔱 α) = 0 := by
  obtain ⟨E, hE, F, hF, hef⟩ := R.exists_bracket_eq_corootVector h𝔱 hα
  let V : Submodule ℂ R.complexLieAlgebra := ⨆ β ∈ S, R.cartanRootSpace 𝔱 β
  let ad := LieAlgebra.ad ℂ R.complexLieAlgebra
  let H := R.corootVector 𝔱 α
  let Hc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra)
  have hEV : ∀ Z ∈ V, ad E Z ∈ V := fun Z hZ =>
    R.ad_mapsTo_biSup_cartanRootSpace hE S hplus hZ
  have hFV : ∀ Z ∈ V, ad F Z ∈ V := fun Z hZ =>
    R.ad_mapsTo_biSup_cartanRootSpace hF S hminus hZ
  have hComm : ad Hc = ad E * ad F - ad F * ad E := by
    rw [show Hc = ⁅E, F⁆ from hef.symm, LieHom.map_lie]
    rfl
  have hHV : ∀ Z ∈ V, ad Hc Z ∈ V := fun Z hZ => by
    rw [hComm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    exact V.sub_mem (hEV _ (hFV Z hZ)) (hFV _ (hEV Z hZ))
  have hzero : LinearMap.trace ℂ V ((ad Hc).restrict hHV) = 0 := by
    have heq : (ad Hc).restrict hHV =
        (ad E).restrict hEV * (ad F).restrict hFV - (ad F).restrict hFV * (ad E).restrict hEV := by
      refine LinearMap.ext fun Z => Subtype.ext ?_
      change ad Hc (Z : R.complexLieAlgebra) = ad E (ad F Z) - ad F (ad E Z)
      exact LinearMap.congr_fun hComm (Z : R.complexLieAlgebra)
    rw [heq]
    exact LinearMap.trace_lie ((ad E).restrict hEV) ((ad F).restrict hFV)
  have hmaps (β : 𝔱 →ₗ[ℝ] ℂ) :
      Set.MapsTo (ad Hc) (R.cartanRootSpace 𝔱 β) (R.cartanRootSpace 𝔱 β) := by
    intro Y hY
    change ⁅Hc, Y⁆ ∈ R.cartanRootSpace 𝔱 β
    rw [(R.mem_cartanRootSpace 𝔱).mp hY H]
    exact Submodule.smul_mem _ _ hY
  have htrace (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : β ∈ S) :
      LinearMap.trace ℂ (R.cartanRootSpace 𝔱 β) ((ad Hc).restrict (hmaps β)) = β H := by
    have heq : (ad Hc).restrict (hmaps β) = β H • LinearMap.id := by
      refine LinearMap.ext fun Y => Subtype.ext ?_
      exact (R.mem_cartanRootSpace 𝔱).mp Y.property H
    rw [heq, map_smul, LinearMap.trace_id, R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan
      (show R.IsCartanRoot 𝔱 β from hroots β hβ), Nat.cast_one, smul_eq_mul, mul_one]
  have hsum := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup S
    ((R.iSupIndep_cartanRootSpace h𝔱.1).comp Subtype.val_injective) hmaps V rfl hHV
  rw [hzero] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun β hβ => (htrace β hβ).symm

private theorem rootPairing_self_pos (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    0 < R.rootPairing 𝔱 α α := by
  have hc := R.isCorootVector_corootVector 𝔱
    (R.exists_corootVector_of_isCartanSubalgebra 𝔱 h𝔱.1 α)
  let H := R.corootVector 𝔱 α
  have hH : (H : R.lieAlgebra) ≠ 0 := by
    intro h0
    apply hα.1
    refine LinearMap.ext fun Y => Complex.ext ?_ ?_
    · simpa using (compactCartanRootNegation R 𝔱 h𝔱 α hα).1 Y
    · have hY := hc Y
      change -traceForm ((H : R.lieAlgebra) : A) ((Y : R.lieAlgebra) : A) = (α Y).im at hY
      rw [h0, ZeroMemClass.coe_zero, traceForm_zero_left, neg_zero] at hY
      simpa using hY.symm
  change 0 < (α H).im
  rw [← hc H]
  exact R.neg_traceForm_self_pos (h𝔱.2 H.2) hH

private theorem rootPairing_two_rho_pos_of_isSimpleRoot (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {α : 𝔱 →ₗ[ℝ] ℂ} (hα : IsSimpleRoot Δ α) :
    0 < R.rootPairing 𝔱 (2 • rho Δ) α := by
  classical
  let S := R.positiveRootsFinset h𝔱 hΔ
  let T := S.filter fun β => ¬ ∃ t : ℝ, β = t • α
  have hmem (β : 𝔱 →ₗ[ℝ] ℂ) : β ∈ T ↔ β ∈ Δ ∧ ¬ ∃ t : ℝ, β = t • α := by
    simp [T, S]
  have hroot := IsPositiveSystem.isRoot R 𝔱 hΔ hα.1
  have hsum := R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ
  obtain ⟨X₀, hreg, rfl⟩ := hΔ
  have hplus (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : β ∈ T) (hn : R.cartanRootSpace 𝔱 (α + β) ≠ ⊥) :
      α + β ∈ T := by
    obtain ⟨hβ, hβind⟩ := (hmem β).mp hβ
    have hpos : 0 < ((α + β) X₀).im := by
      rw [LinearMap.add_apply, Complex.add_im]
      exact add_pos hα.1.2 hβ.2
    refine (hmem _).mpr ⟨⟨⟨fun hzero => ?_, hn⟩, hpos⟩, ?_⟩
    · simp [hzero] at hpos
    · rintro ⟨t, ht⟩
      exact hβind ⟨t - 1, by rw [sub_smul, one_smul, ← ht]; abel⟩
  have hminus (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : β ∈ T) (hn : R.cartanRootSpace 𝔱 (-α + β) ≠ ⊥) :
      -α + β ∈ T := by
    obtain ⟨hβ, hβind⟩ := (hmem β).mp hβ
    have hr : R.IsRoot 𝔱 (-α + β) :=
      ⟨fun hz => hβind ⟨1, by rw [one_smul]; exact (neg_add_eq_zero.mp hz).symm⟩, hn⟩
    refine (hmem _).mpr ⟨⟨hr, ?_⟩, ?_⟩
    · have hneg := compactCartanRootNegation R 𝔱 h𝔱 _ hr
      have him : ((-α + β) X₀).im ≠ 0 := fun h =>
        hreg _ hr (Complex.ext (by rw [hneg.1 X₀, Complex.zero_re]) (by rw [h, Complex.zero_im]))
      rcases lt_or_gt_of_ne him with hlt | hgt
      · exact (hα.2 β hβ (-(-α + β))
          ⟨hneg.2, by simpa only [LinearMap.neg_apply, Complex.neg_im, neg_pos] using hlt⟩
          (by abel)).elim
      · exact hgt
    · rintro ⟨t, ht⟩
      exact hβind ⟨t + 1, by rw [add_smul, one_smul, ← ht]; abel⟩
  let H := R.corootVector 𝔱 α
  have hzeroC := R.sum_roots_apply_eq_zero_of_ad_invariant h𝔱 hroot T
    (fun β hβ => ((hmem β).mp hβ).1.1) hplus hminus
  have hzero : ∑ β ∈ T, (β H).im = 0 := by
    change ∑ β ∈ T, Complex.imLm (β H) = 0
    simpa only [map_sum, map_zero] using congrArg Complex.imLm hzeroC
  have hself : 0 < (α H).im := R.rootPairing_self_pos h𝔱 hroot
  have hpos : 0 < ∑ β ∈ S.filter (fun β => ¬¬∃ t : ℝ, β = t • α), (β H).im := by
    apply Finset.sum_pos'
    · intro β hβ
      obtain ⟨hβ, t, rfl⟩ := Finset.mem_filter.mp hβ |>.imp
        (fun h => (R.mem_positiveRootsFinset h𝔱 _).mp h) not_not.mp
      have ht : 0 < t := by
        have he : 0 < t * (α X₀).im := by
          simpa only [LinearMap.smul_apply, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hβ.2
        exact pos_of_mul_pos_left he hα.1.2.le
      simpa only [LinearMap.smul_apply, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using mul_nonneg ht.le hself.le
    · refine ⟨α, Finset.mem_filter.mpr ⟨(R.mem_positiveRootsFinset h𝔱 _).mpr hα.1, ?_⟩, hself⟩
      exact not_not.mpr ⟨1, (one_smul ℝ α).symm⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun β => ¬ ∃ t : ℝ, β = t • α)
    (fun β => (β H).im)
  change ∑ β ∈ T, (β H).im + _ = _ at hsplit
  rw [hzero, zero_add] at hsplit
  rw [← hsum]
  change 0 < Complex.imLm ((∑ β ∈ S, β) H)
  rw [LinearMap.sum_apply, map_sum]
  change 0 < ∑ β ∈ S, (β H).im
  exact hsplit ▸ hpos

/-- Twice the half sum of positive roots pairs positively with every positive root. -/
theorem isStrictlyDominant_two_rho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) : R.IsStrictlyDominant 𝔱 Δ (2 • rho Δ) := by
  classical
  let S := R.positiveRootsFinset h𝔱 hΔ
  have hs (α : 𝔱 →ₗ[ℝ] ℂ) : α ∈ S ↔ α ∈ Δ := R.mem_positiveRootsFinset h𝔱 hΔ
  have hΔ' := hΔ
  obtain ⟨X₀, _, hΔeq⟩ := hΔ'
  have hγ (α : 𝔱 →ₗ[ℝ] ℂ) (hα : α ∈ Δ) : 0 < (α X₀).im := (hΔeq ▸ hα).2
  let height (α : 𝔱 →ₗ[ℝ] ℂ) := (S.filter fun β => (β X₀).im < (α X₀).im).card
  have hlt {α β : 𝔱 →ₗ[ℝ] ℂ} (hβ : β ∈ Δ) (h : (β X₀).im < (α X₀).im) :
      height β < height α := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun γ hγ => ?_).2
      ⟨β, Finset.mem_filter.mpr ⟨(hs β).mpr hβ, h⟩, fun hh => (Finset.mem_filter.mp hh).2.false⟩)
    obtain ⟨hγ, hγlt⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγ, hγlt.trans h⟩
  intro α hα
  suffices hn : ∀ n : ℕ, ∀ β ∈ Δ, height β = n → 0 < R.rootPairing 𝔱 (2 • rho Δ) β from
    hn _ α hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β hβ hheight
    by_cases hsimple : IsSimpleRoot Δ β
    · exact R.rootPairing_two_rho_pos_of_isSimpleRoot h𝔱 hΔ hsimple
    · obtain ⟨γ, hγΔ, δ, hδΔ, rfl⟩ : ∃ γ ∈ Δ, ∃ δ ∈ Δ, β = γ + δ := by
        by_contra hn
        push Not at hn
        exact hsimple ⟨hβ, hn⟩
      have hγlt : height γ < n := hheight ▸ hlt hγΔ (by
        simp only [LinearMap.add_apply, Complex.add_im]
        exact lt_add_of_pos_right _ (hγ δ hδΔ))
      have hδlt : height δ < n := hheight ▸ hlt hδΔ (by
        simp only [LinearMap.add_apply, Complex.add_im]
        exact lt_add_of_pos_left _ (hγ γ hγΔ))
      simpa only [R.rootPairing_eq_im_apply_corootVector 𝔱 h𝔱.1 (2 • rho Δ),
        LinearMap.add_apply, Complex.add_im] using
        add_pos (ih _ hγlt γ hγΔ rfl) (ih _ hδlt δ hδΔ rfl)

/-- Shifting a dominant parameter by twice the half sum gives a regular Harish-Chandra
parameter with the same positive system. -/
theorem regularHarishChandraParameter_add_two_rho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ} (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    R.IsHarishChandraParameter 𝔱 (lam + 2 • rho Δ) ∧
      R.IsRegularParameter 𝔱 (lam + 2 • rho Δ) ∧ R.positiveRootsOfForm 𝔱 (lam + 2 • rho Δ) = Δ := by
  have hshift := R.isStrictlyDominant_two_rho h𝔱 hΔ
  have hreg := R.regular_shift_of_isDominant h𝔱 hΔ hdom hshift
  refine ⟨⟨Δ, hΔ, fun α hα => ?_, R.isAnalyticallyIntegral_add_two_rho_sub_rho h𝔱 hΔ hint⟩, hreg⟩
  change 0 ≤ (lam (R.corootVector 𝔱 α) + (2 • rho Δ) (R.corootVector 𝔱 α)).im
  rw [Complex.add_im]
  exact add_nonneg (hdom α hα) (hshift α hα).le

end Langlands.RealReductive.RealReductiveGroup
