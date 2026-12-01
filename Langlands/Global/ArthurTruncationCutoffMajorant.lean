import Langlands.Global.ArthurTruncationCutoff
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicEisensteinGlobalMajorant
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.ArthurTruncationWeyl
import Langlands.Global.ImaginaryAxisCoordinates

/-! # A polynomial majorant for the hatted truncation sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces RepresentationGrowth
  Langlands.Automorphic.GroupSchemeFunctions Idempotence

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Δ" => simpleRelativeRoots i ν
local notation "A" => AdelicGroupPoints F G
local notation "p(" J ")" => Standard.parabolicHom i ν J
local notation "P(" J ")" => Standard.parabolicScheme i ν J
local notation "w" => ArthurRelative.weight hG hi ν D Δ

omit [IsAffine G.X.left] in
include hν in
private theorem exists_regularParameter_dominating_cutoff {J : Set (characterLattice T)}
    (hJ : J ⊆ Δ) (Tp : V T) (R : ℝ) :
    ∃ (lam : ComplexCharacterParameter F (P(J))) (C : ℝ), 0 < C ∧
      IsStandardRegularParameter D J R lam ∧
      ∀ x : A, ‖chamberCutoff hG hi D hK hρ J Tp x‖ ≤
        C * ‖(isIwasawaCompact_standard hG hi hν hK hJ).heightPower lam x‖ := by
  let : Fintype Δ := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let βs : Finset Δ := Finset.univ
  let c (β : Δ) : ℝ := if β.val ∈ J then 0 else max R 0 + 1
  let χ : Vstar T := ∑ β ∈ βs, c β • Idempotence.fundamentalWeight hG hi hν D β
  have hpair (α : Δ) : pair T χ (D.realCoroot (simpleToRelativeRoot i ν α)) = c α := by
    change ((pair T).flip (D.realCoroot (simpleToRelativeRoot i ν α))) χ = c α
    unfold χ
    rw [map_sum, Finset.sum_eq_single α]
    · rw [map_smul, LinearMap.flip_apply, Idempotence.pair_fundamentalWeight_coroot]
      simp
    · intro β _ hβα
      rw [map_smul, LinearMap.flip_apply, Idempotence.pair_fundamentalWeight_coroot, ite_eq_right hβα, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hχ : χ ∈ corootAnnihilator i D J := by
    rw [mem_corootAnnihilator]
    intro α hα
    let β : Δ := ⟨α.val, hJ hα⟩
    change pair T χ (D.realCoroot (simpleToRelativeRoot i ν β)) = 0
    rw [hpair]
    exact ite_eq_left hα
  rw [← (parabolicSpacesComparison F G hG T i hi ν hν D J hJ).2.1] at hχ
  obtain ⟨m, hm⟩ := hχ
  let lam : ComplexCharacterParameter F (P(J)) := ImaginaryAxis.complexify m
  have hreal : (parameterRealPart F (P(J))).comp ImaginaryAxis.complexify = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro u ψ
    change (u : ℂ).re ⊗ₜ[ℤ] ψ = u ⊗ₜ[ℤ] ψ
    rw [Complex.ofReal_re]
  have hlam : parameterRealPart F (P(J)) lam = m := LinearMap.congr_fun hreal m
  refine ⟨lam, Real.exp (-pair T χ Tp), Real.exp_pos _, ?_, fun x => ?_⟩
  · intro α hα hnJ
    rw [hlam, hm, corootVector, dite_eq_left (simpleToRelativeRoot i ν ⟨α, hα⟩).property,
      hpair ⟨α, hα⟩]
    change R < if α ∈ J then 0 else max R 0 + 1
    rw [ite_eq_right hnJ]
    exact (le_max_left R 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · let hx := height hi hK hρ x
    rw [IsIwasawaCompact.norm_heightPower, hlam,
      ← toCharacterDual_height hG hi hν hK hρ hJ x, realParameterPairing_toCharacterDual,
      ← Real.exp_add]
    change ‖chamberCutoff hG hi D hK hρ J Tp x‖ ≤
      Real.exp (-pair T χ Tp + pair T (restrictToTorus F i ν J m) hx)
    rw [hm]
    unfold chamberCutoff
    rw [ArthurRelative.tauHat_eq hG hi D J subset_rfl]
    split_ifs with h
    · simp only [Int.cast_one, norm_one]
      apply Real.one_le_exp_iff.mpr
      rw [neg_add_eq_sub, ← map_sub]
      change ((pair T).flip (hx - Tp)) χ ≥ 0
      unfold χ
      rw [map_sum]
      apply Finset.sum_nonneg
      intro β _
      rw [map_smul, LinearMap.flip_apply, Idempotence.pair_fundamentalWeight hG hi hν D]
      by_cases hβ : β.val ∈ J
      · simp [c, hβ]
      · rw [smul_eq_mul, show c β = max R 0 + 1 from ite_eq_right hβ]
        exact mul_nonneg (add_nonneg (le_max_right _ _) zero_le_one) (h β.val ⟨β.property, hβ⟩).le
    · simp only [Int.cast_zero, norm_zero]
      exact (Real.exp_pos _).le

include hν in
/-- The absolute summands for a shifted hatted chamber have a summable majorant times a
fixed power of matrix height. The inducing function is left invariant under the adelic radical
and rational Levi and has moderate growth. -/
theorem exists_chamberCutoff_cosetMajorant {J : Set (characterLattice T)} (hJ : J ⊆ Δ)
    (Tp : V T) {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hClosed : IsClosedSubgroup rho) (f : A → ℂ)
    (hf : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (p(J)) (Standard.unipotentToParabolic i ν J)
        (Standard.leviToParabolic i ν J)) f) (hg : HasModerateGrowthFunction F G rho f) :
    ∃ (b : ParabolicRationalCosets F (p(J)) → ℝ) (r : ℝ),
      Summable b ∧ (∀ j, 0 ≤ b j) ∧ 0 ≤ r ∧
      ∀ (x : A) (j : ParabolicRationalCosets F (p(J))),
        let y := ((j.out : rationalSubgroup F G) : A) * x
        ‖f y * chamberCutoff hG hi D hK hρ J Tp y‖ ≤ b j * adelicHeight F G rho x ^ r := by
  let fam : StandardParabolicFamily F G := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let I : Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨J, hJ⟩
  let : IsAffine (fam.P I).X.left := fam.affineP I
  let : IsClosedImmersion (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup
  let : Mono fam.i.hom.hom.left := ‹Mono i.hom.hom.left›
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ I', Mono (CommGroupScheme.groupHom (fam.f I')).hom.hom.left := fun I' => by
    let := (fam.isCompatible I').splitComponent.1.isSplitSubtorus.mono
    let := (fam.isCompatible I').levi.isClosedSubgroup.mono
    let := (fam.isCompatible I').parabolic.isClosedSubgroup.mono
    have : Mono (fam.a I' ≫ fam.l I' ≫ fam.p I').hom.hom.left := by
      change Mono ((fam.a I').hom.hom.left ≫ (fam.l I').hom.hom.left ≫ (fam.p I').hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) (fam.isCompatible I').factor_comp)
  have htorus : restrictToTorus F i ν J = fam.torusRestrictReal I := by
    have h : torusToParabolic F i ν J = fam.torus I ≫ fam.l I := by
      apply (Standard.isRepresentedBy_parabolicHom i ν J).hom_ext
      rw [torusToParabolic_comp, Category.assoc]
      exact (fam.torus_comp I).symm
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := hi.isSplitSubtorus.1
  let hP : IsIwasawaCompact (fam.p I) K := isIwasawaCompact_standard hG hi hν hK hJ
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.rootPresentation I) hA hT hG
    (fam.isUnipotentRadical I) hP rho hN hClosed f hf hg
  obtain ⟨R', hR'⟩ := fam.exists_isRegularParameter_of_coroot_lt D I hA hT R
  obtain ⟨lam, C, hC, hreg, hcut⟩ := exists_regularParameter_dominating_cutoff hG hi hν D hK hρ hJ Tp R'
  obtain ⟨b, r, hb, hb₀, hr, hbound⟩ := hR lam (hR' lam fun α ha hn => by
    rw [← htorus]
    exact hreg α ha hn)
  refine ⟨fun j => C * b j, r, hb.mul_left C, fun j => mul_nonneg hC.le (hb₀ j), hr, fun x j => ?_⟩
  let y := ((j.out : rationalSubgroup F G) : A) * x
  change ‖f y * chamberCutoff hG hi D hK hρ J Tp y‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖f y‖ * (C * ‖hP.heightPower lam y‖) := mul_le_mul_of_nonneg_left (hcut y) (norm_nonneg _)
    _ = C * ‖hP.eisensteinTerm f lam x j‖ := by
      rw [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist, norm_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound x j) hC.le

end Langlands.Global.ArthurTruncation
