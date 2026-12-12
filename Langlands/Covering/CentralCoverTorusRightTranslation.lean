import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Covering.CentralCoverTorusCommonDomainStatement
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances

/-! # Right translation of smooth torus sections on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

set_option autoImplicit false

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

omit [IsAffine G.X.left] [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem hasModerateGrowth_rightTranslate (hφ : HasModerateGrowth rho π φ) (b : E) :
    HasModerateGrowth rho π (fun e => φ (e * b)) := by
  obtain ⟨C, hC, R, h⟩ := hφ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨C, hC, R, fun e => ?_⟩
    have he : adelicMatrix F G rho (π (e * b)) = adelicMatrix F G rho (π e) :=
      Subsingleton.elim _ _
    simpa only [adelicSourceNorm, he] using h (e * b)
  let κ : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hκ : 0 < κ := pow_pos (Nat.cast_pos.mpr hN) _
  let S := adelicSourceNorm F G rho
  let B := adelicHeight F G rho
  have hS (x : AdelicGroupPoints F G) : 0 < S x := adelicSourceNorm_pos F G rho hN x
  have hmul (x y : AdelicGroupPoints F G) : S (x * y) ≤ S x * B y := by
    apply le_of_mul_le_mul_left _ hκ
    calc
      κ * S (x * y) = B (x * y) := (adelicHeight_eq_scalar_mul_sourceNorm F G rho _).symm
      _ ≤ B x * B y := adelicHeight_mul_le F G rho hN x y
      _ = κ * (S x * B y) := by
        rw [show B x = κ * S x from adelicHeight_eq_scalar_mul_sourceNorm F G rho x, mul_assoc]
  have hb : 0 < B (π b) := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN _)
  refine ⟨C * B (π b) ^ |R|, mul_pos hC (Real.rpow_pos_of_pos hb _), R, fun e => ?_⟩
  have hpow : S (π e * π b) ^ R ≤ B (π b) ^ |R| * S (π e) ^ R := by
    rcases le_or_gt 0 R with hR | hR
    · rw [abs_of_nonneg hR, mul_comm, ← Real.mul_rpow (hS (π e)).le hb.le]
      exact Real.rpow_le_rpow (hS _).le (hmul (π e) (π b)) hR
    · have hundo : S (π e) ≤ S (π e * π b) * B (π b) := by
        simpa only [mul_inv_cancel_right, adelicHeight_inv, B] using
          hmul (π e * π b) (π b)⁻¹
      have hrev := Real.rpow_le_rpow_of_nonpos (hS (π e)) hundo hR.le
      rw [Real.mul_rpow (hS _).le hb.le] at hrev
      rw [abs_of_neg hR, Real.rpow_neg hb.le, ← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hb R)).2 hrev
  rw [mul_assoc]
  exact (h (e * b)).trans (by simpa only [map_mul] using mul_le_mul_of_nonneg_left hpow hC.le)

private theorem smoothAutomorphic_rightTranslate_mul (hG : IsConnectedReductive G)
    (hπ : IsFiniteCentralCovering π) {Γ : Subgroup E}
    (hφ : IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ φ) (b : E) (a : ℂ) :
    IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ (fun e => a * φ (e * b)) := by
  obtain ⟨hInv, hSm, hZ, hGrowth⟩ := hφ
  let ψ : E → ℂ := fun e => φ (e * b)
  have hψ : IsSmoothFunction π ψ := hSm.rightTranslate hπ b
  have hψa : IsSmoothFunction π (a • ψ) := by
    obtain ⟨L, hL, hfixed⟩ := hψ.2.2
    refine ⟨continuous_const.mul hψ.1, ?_, L, hL, ?_⟩
    · intro e
      obtain ⟨h, hh⟩ := hψ.2.1 e
      exact ⟨a • h, hh.smul a⟩
    · intro l hl e
      change a * ψ (e * l) = a * ψ e
      rw [hfixed l hl e]
  refine ⟨fun g hg e => ?_, hψa, ?_, ?_⟩
  · change a * φ (g * e * b) = a * φ (e * b)
    rw [mul_assoc, hInv g hg (e * b)]
  · obtain ⟨J, hJ, hAnn⟩ := hZ.rightTranslate hcalc hG hπ hSm b
    refine ⟨J, hJ, fun z hz e k hk => ?_⟩
    obtain ⟨h, hh⟩ := hψ.2.1 e
    have hha : IsArchimedeanSlice π (a • ψ) e (a • h : InfinitePlotSmoothFunctions F G).val :=
      hh.smul a
    have hzero : (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0 :=
      hAnn z hz e h hh
    change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val k).val 1 = 0
    rw [← coverEnvelopingValue_of_slice hcalc hπ hψa z.val hk,
      coverEnvelopingValue_of_slice hcalc hπ hψa z.val hha, map_smul]
    change a * (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
    rw [hzero, mul_zero]
  · obtain ⟨C, hC, R, hbound⟩ := hasModerateGrowth_rightTranslate hGrowth b
    refine ⟨(‖a‖ + 1) * C, mul_pos (by positivity) hC, R, fun e => ?_⟩
    calc
      ‖a * ψ e‖ = ‖a‖ * ‖ψ e‖ := norm_mul _ _
      _ ≤ ‖a‖ * (C * adelicSourceNorm F G rho (π e) ^ R) :=
        mul_le_mul_of_nonneg_left (hbound e) (norm_nonneg _)
      _ ≤ (‖a‖ + 1) * (C * adelicSourceNorm F G rho (π e) ^ R) :=
        mul_le_mul_of_nonneg_right (by linarith) ((norm_nonneg _).trans (hbound e))
      _ = _ := by rw [mul_assoc]

variable {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  [LocallyOfFiniteType P.X.hom] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K L : Subgroup (AdelicGroupPoints F G)}

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsClosedImmersion p.hom.hom.left] [IsTopologicalGroup E] in
/-- The torus inducing subgroup projects into the adelic parabolic. -/
theorem IsCoverTorusInducingCharacter.le_parabolicRange
    {M : GroupScheme (Spec (CommRingCat.of F))} {l : M ⟶ P}
    {σ : rationalSubgroup F G →* E} {H : Subgroup E} {χ : H →* ℂˣ}
    (hχ : IsCoverTorusInducingCharacter π p l σ H χ) :
    H ≤ ((map F P G p).toMonoidHom.range).comap π := by
  have hH : H ≤ ((map F M G (l ≫ p)).toMonoidHom.range).comap π := by
    rw [← hχ.2.1]
    exact inf_le_left
  intro x hx
  obtain ⟨y, hy⟩ := hH hx
  exact ⟨map F M P l y, (map_comp_apply_of_hom l y).symm.trans hy⟩

/-- Right translation and scalar multiplication preserve a smooth torus section at
any second Iwasawa compact for the same parabolic. -/
def CoverSmoothTorusRightTranslationStatement
    (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L) : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsTopologicalGroup E›;
  IsConnectedReductive G → IsFiniteCentralCovering π →
    ∀ (Γ H : Subgroup E) (χ : H →* ℂˣ),
      H ≤ ((map F P G p).toMonoidHom.range).comap π →
      ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ,
        ∀ (b : E) (a : ℂ),
          (fun e => a * φ (e * b)) ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hL H χ

theorem coverSmoothTorusRightTranslation (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L) :
    CoverSmoothTorusRightTranslationStatement (π := π) (rho := rho) hcalc hK hL := by
  intro hG hπ Γ H χ hH f hf b a
  refine ⟨smoothAutomorphic_rightTranslate_mul hcalc hG hπ hf.1 b a, fun t e => ?_⟩
  have hw : hK.heightPower (halfModulusParameter F P) (π t) =
      hL.heightPower (halfModulusParameter F P) (π t) := by
    obtain ⟨x, hx⟩ := hH t.property
    have he : map F P G p x = π t := hx
    simp only [← he, IsIwasawaCompact.heightPower, hK.height_map, hL.height_map]
  change a * f (t * e * b) =
    (χ t : ℂ) * hL.heightPower (halfModulusParameter F P) (π t) * (a * f (e * b))
  rw [mul_assoc (t : E), hf.2 t (e * b), hw]
  ring

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Right translation by `b⁻¹` transports compact finiteness to the compact
conjugated by `π b` inverse. -/
theorem IsInfiniteSubgroupFinite.rightTranslate_conjInv
    (hφ : IsInfiniteSubgroupFinite π (K.comap (ofInfinite F G).toMonoidHom) φ) (b : E) :
    IsInfiniteSubgroupFinite π
      ((K.map (MulAut.conj (π b)⁻¹).toMonoidHom).comap (ofInfinite F G).toMonoidHom)
      (fun e => φ (e * b⁻¹)) := by
  let K' := K.map (MulAut.conj (π b)⁻¹).toMonoidHom
  let H := infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom)
  let H' := infiniteSubgroupPreimage π (K'.comap (ofInfinite F G).toMonoidHom)
  let S := Submodule.span ℂ (Set.range fun k : H => fun e : E => φ (e * k))
  let : FiniteDimensional ℂ S := hφ
  let T : (E → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun f e => f (e * b⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : H' =>
    fun e : E => φ (e * k * b⁻¹)))
  apply Submodule.finiteDimensional_of_le (S₂ := S.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : b * k * b⁻¹ ∈ H := by
    obtain ⟨x, hx, hxk⟩ := k.property
    have hx' : ofInfinite F G x ∈ K' := hx
    have hxK := (Subgroup.mem_map_equiv (f := MulAut.conj (π b)⁻¹)).mp hx'
    rw [MulAut.conj_symm_apply, inv_inv] at hxK
    let bInf := infinite F G (π b)
    have he : π b * ofInfinite F G x * (π b)⁻¹ =
        ofInfinite F G (bInf * x * bInf⁻¹) := by
      apply (split F G).injective
      simp only [split_apply, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite,
        Prod.inv_mk, Prod.mk_mul_mk, mul_one, inv_one, mul_inv_cancel, bInf]
    refine ⟨bInf * x * bInf⁻¹, ?_, ?_⟩
    · change ofInfinite F G (bInf * x * bInf⁻¹) ∈ K
      rwa [← he]
    · change ofInfinite F G (bInf * x * bInf⁻¹) = π (b * k * b⁻¹)
      change ofInfinite F G x = π k at hxk
      rw [← he, map_mul, map_mul, map_inv, hxk]
  let k₀ : H := ⟨b * k * b⁻¹, hk⟩
  refine ⟨fun e => φ (e * k₀), Submodule.subset_span ⟨k₀, rfl⟩, ?_⟩
  funext e
  change φ (e * b⁻¹ * (b * k * b⁻¹)) = φ (e * k * b⁻¹)
  congr 1
  group

end Langlands.Covering.CentralCover
