import Langlands.Global.AdelicEisensteinRegularizedPairingVanishingReduction
import Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionStatement
import Langlands.Global.AdelicRelativeEisensteinGenericCentreOperators
import Langlands.Global.AdelicRelativeEisensteinSplitExponent
import Langlands.Global.AdelicLeviRegularizedPairingSpectralCriterion

/-! # Vanishing of regularized values by spectral separation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions ArthurTruncation ArthurParabolicSpaces Langlands.Analysis.Meromorphic
  StandardParabolicFamily.NestedLeviParabolic

section Operators

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "famS" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "A" => AdelicGroupPoints F G
local notation "Λ(" R ")" => ComplexCharacterParameter F ((famS).P R)
local notation "Λℝ(" R ")" => RealCharacterParameter F ((famS).P R)
local notation "QIdx" => ArthurTruncation.StandardIndex hG hi ν
private abbrev pairingIndex (S : QIdx) : Idx :=
  ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩

local notation "idx(" S ")" => pairingIndex hG hi S

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
  relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

private local instance (J : Idx) : IsAffine ((famS).M J).X.left := (famS).affineM J

private def HasSplitExponentAt (J : Idx) (φ : A → ℂ) (x : Λ(J)) : Prop :=
  ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F ((famS).M J), ∀ g : A,
    φ (map F _ G ((famS).p J) (map F _ _ ((famS).l J) a) * g) =
      parameterPower F _ x (map F _ _ ((famS).l J) a) * φ g

private def LeviCentreActsBy (J : Idx) (z : AdelicEnvelopingCenter F ((famS).M J) ((famS).leviSmooth J))
    (φ : A → ℂ) (s : ℂ) : Prop :=
  ∀ g : A, ∃ hb : (fun b => φ (map F _ G ((famS).l J ≫ (famS).p J)
      (ofInfinite F ((famS).M J) b) * g)) ∈ InfinitePlotSmoothFunctions F ((famS).M J),
    (plotSmoothCenterAction F ((famS).M J) ((famS).leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ((famS).M J) ((famS).leviSmooth J)) z ⟨_, hb⟩).val 1 = s * φ g

omit [NumberField F] in
private theorem parameterConj_twice {P : GroupScheme (Spec (CommRingCat.of F))}
    (x : ComplexCharacterParameter F P) :
    parameterConj F P (parameterConj F P x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ => simp only [parameterConj_tmul, starRingEnd_apply, star_star]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 4000000 in
/-- The central-character condition over the standard Levi scheme, restated over the Levi of
the family, which is the same group scheme. -/
private theorem centralCharacter_familyLevi (SQ : QIdx) (φ : A → ℂ) (x : Λ(idx(SQ)))
    (h : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots),
      ∀ g : A,
        φ (map F _ G (Standard.parabolicHom i ν SQ.roots)
          (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) * g) =
          parameterPower F (Standard.parabolicScheme i ν SQ.roots) x
            (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) * φ g) :
    ∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F ((famS).M idx(SQ)), ∀ g : A,
      φ (map F ((famS).M idx(SQ)) G ((famS).l idx(SQ) ≫ (famS).p idx(SQ)) m * g) =
        parameterPower F ((famS).P idx(SQ)) x
          (map F ((famS).M idx(SQ)) ((famS).P idx(SQ)) ((famS).l idx(SQ)) m) * φ g := by
  intro m hm g
  rw [map_comp_apply_of_hom]
  exact h m hm g

variable {K : Subgroup (AdelicGroupPoints F G)}
  (SQ : ArthurTruncation.StandardIndex hG hi ν)
  (hKQ : IsIwasawaCompact (Standard.parabolicHom i ν SQ.roots) K)
  {I₁ I₂ J : StandardIndex F G i ν} (hJ : J = pairingIndex hG hi SQ) (h₁ : I₁ ≤ J) (h₂ : I₂ ≤ J)
  (t₁ : StandardParabolicFamily.NestedLeviParabolic (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν) I₁ J)
  (t₂ : StandardParabolicFamily.NestedLeviParabolic (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν) I₂ J)
  (hK₁ : IsIwasawaCompact ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).p I₁) K)
  (hK₂ : IsIwasawaCompact ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).p I₂) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)

set_option maxHeartbeats 5900000 in
include hJ in
private theorem exists_genericOperators_of_proper
    (hproper : I₁ < J ∨ I₂ < J) (hClosed : IsClosedSubgroup rho)
    (hMax : IsMaximalCompactSubgroup F G K)
    (ψ₁ ψ₂ : A → ℂ)
    (hψ₁ : IsSquareIntegrableInducedForm K hK₁.isCompact rho hs (adelicDifferentialCommutator_of_smooth F G hs)
      ((famS).p I₁) ((famS).iU I₁) ((famS).l I₁) ψ₁)
    (hψ₂ : IsSquareIntegrableInducedForm K hK₂.isCompact rho hs (adelicDifferentialCommutator_of_smooth F G hs)
      ((famS).p I₂) ((famS).iU I₂) ((famS).l I₂) ψ₂)
    (E₁ : Λ(I₁) → A → ℂ) (D₁ : Set Λ(I₁)) (E₂ : Λ(I₂) → A → ℂ) (D₂ : Set Λ(I₂))
    (hE₁ : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₁ lam g) D₁)
    (hE₂ : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₂ lam g) D₂)
    (hReg₁ : ∃ R : ℝ, ∀ lam, t₁.IsIntrinsicRegularParameter h₁ R lam →
      E₁ lam = t₁.relativeEisensteinSeries (hK₁.parameterTwist ψ₁ lam))
    (hReg₂ : ∃ R : ℝ, ∀ lam, t₂.IsIntrinsicRegularParameter h₂ R lam →
      E₂ lam = t₂.relativeEisensteinSeries (hK₂.parameterTwist ψ₂ lam))
    {n₁ n₂ : ℕ} (e₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] Λℝ(I₁)) (e₂ : (Fin n₂ → ℝ) ≃ₗ[ℝ] Λℝ(I₂)) :
    let Y := equalAmbientParameterSubmodule i ν I₁.val I₂.val e₁ e₂
    ∃ S : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)), IsClosed S ∧ (Y : Set _) ⊆ closure ((Y : Set _) \ S) ∧
      ∀ y ∉ S,
        let u₁ := imaginaryParameter F ((famS).P I₁) (e₁ y.1)
        let u₂ := imaginaryParameter F ((famS).P I₂) (e₂ y.2)
        u₁ ∈ D₁ → u₂ ∈ D₂ → E₁ u₁ ≠ 0 → E₂ u₂ ≠ 0 →
        ∀ x₁ x₂ : Λ(idx(SQ)),
          HasSplitExponentAt hG hi hν (idx(SQ)) (E₁ u₁) x₁ →
          HasSplitExponentAt hG hi hν (idx(SQ)) (E₂ u₂) x₂ →
          ∃ (a b : Λ(idx(SQ))) (z : AdelicEnvelopingCenter F ((famS).M (idx(SQ))) ((famS).leviSmooth (idx(SQ))))
            (s₁ s₂ : ℂ),
            (a + x₁) + parameterConj F _ (b + x₂) = 0 ∧
            (s₁ = 0 ∧ s₂ = 1 ∨ s₁ = 1 ∧ s₂ = 0) ∧
            LeviCentreActsBy hG hi hν (idx(SQ)) z (hKQ.parameterTwist (E₁ u₁) a) s₁ ∧
            LeviCentreActsBy hG hi hν (idx(SQ)) (adelicCenterAdjoint ((famS).leviSmooth (idx(SQ))) z)
              (hKQ.parameterTwist (E₂ u₂) b) s₂ := by
  classical
  subst J
  let J := idx(SQ)
  have hReg₁' : ∃ R : ℝ, ∀ lam,
      (intrinsicRootPresentation (fam := (famS)) h₁).IsRegularParameter
        (((famS).intrinsicStandardFamily J).isCompatible
          ((famS).intrinsicStandardIndex J I₁ h₁)).splitComponent.1.1.1
        ((famS).intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.1 R
        ((famS).intrinsicNestedParameterEquiv h₁ lam) →
      E₁ lam = t₁.relativeEisensteinSeries (hK₁.parameterTwist ψ₁ lam) := by
    obtain ⟨R, hR⟩ := hReg₁
    exact ⟨R, fun lam hl => hR lam
      (by simpa only [IsIntrinsicRegularParameter, t₁.parameterRestrict_intrinsicPresentation h₁] using hl)⟩
  have hReg₂' : ∃ R : ℝ, ∀ lam,
      (intrinsicRootPresentation (fam := (famS)) h₂).IsRegularParameter
        (((famS).intrinsicStandardFamily J).isCompatible
          ((famS).intrinsicStandardIndex J I₂ h₂)).splitComponent.1.1.1
        ((famS).intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.1 R
        ((famS).intrinsicNestedParameterEquiv h₂ lam) →
      E₂ lam = t₂.relativeEisensteinSeries (hK₂.parameterTwist ψ₂ lam) := by
    obtain ⟨R, hR⟩ := hReg₂
    exact ⟨R, fun lam hl => hR lam
      (by simpa only [IsIntrinsicRegularParameter, t₂.parameterRestrict_intrinsicPresentation h₂] using hl)⟩
  have hExp₁ := t₁.relativeEisensteinSplitExponent h₁ hK₁ ψ₁ hψ₁.1.1 hψ₁.2.1 E₁ D₁ hE₁ hReg₁'
  have hExp₂ := t₂.relativeEisensteinSplitExponent h₂ hK₂ ψ₂ hψ₂.1.1 hψ₂.2.1 E₂ D₂ hE₂ hReg₂'
  have hZero (φ : A → ℂ) : hKQ.parameterTwist φ 0 = φ := by
    funext g
    simp only [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower, map_zero,
      LinearMap.zero_apply, Complex.exp_zero, mul_one]
  rcases hproper with hProper₁ | hProper₂
  · obtain ⟨S, hSc, hSd, hS⟩ :=
      relativeEisensteinGenericCentreOperators hG hi hν t₁ t₂ h₁ h₂ hK₁ hK₂ hKQ rho hs hProper₁
        hClosed hMax ψ₁ ψ₂ hψ₁ hψ₂ E₁ D₁ E₂ D₂ hE₁ hE₂ hReg₁ hReg₂ e₁ e₂
    refine ⟨S, hSc, hSd, ?_⟩
    intro y hy u₁ u₂ hy₁ hy₂ hn₁ hn₂ x₁ x₂ hx₁ hx₂
    let c₁ := (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + u₁)
    let c₂ := (famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂) + u₂)
    obtain rfl := (hExp₁ u₁ hy₁).2 x₁ hx₁ hn₁
    obtain rfl := (hExp₂ u₂ hy₂).2 x₂ hx₂ hn₂
    obtain ⟨z, hKill, hFix⟩ := hS y hy hy₁ hy₂
    refine ⟨0, -parameterConj F _ c₁ - c₂, z, 0, 1, ?_, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · change (0 + c₁) + parameterConj F _ ((-parameterConj F _ c₁ - c₂) + c₂) = 0
      rw [zero_add, sub_add_cancel, map_neg, parameterConj_twice, add_neg_cancel]
    · simpa only [LeviCentreActsBy, hZero, zero_mul] using hKill
    · simpa only [LeviCentreActsBy, one_mul] using hFix
  · obtain ⟨S, hSc, hSd, hS⟩ :=
      relativeEisensteinGenericCentreOperators hG hi hν t₂ t₁ h₂ h₁ hK₂ hK₁ hKQ rho hs hProper₂
        hClosed hMax ψ₂ ψ₁ hψ₂ hψ₁ E₂ D₂ E₁ D₁ hE₂ hE₁ hReg₂ hReg₁ e₂ e₁
    let sw := Homeomorph.prodComm (Fin n₁ → ℝ) (Fin n₂ → ℝ)
    let Y := equalAmbientParameterSubmodule i ν I₁.val I₂.val e₁ e₂
    let Y' := equalAmbientParameterSubmodule i ν I₂.val I₁.val e₂ e₁
    have hSw (y : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : sw y ∈ Y' ↔ y ∈ Y := by
      change restrictToTorus F i ν I₂.val (e₂ y.2) - restrictToTorus F i ν I₁.val (e₁ y.1) ∈
        relativeRootSpanReal i ↔ restrictToTorus F i ν I₁.val (e₁ y.1) -
        restrictToTorus F i ν I₂.val (e₂ y.2) ∈ relativeRootSpanReal i
      rw [← neg_sub]
      exact (relativeRootSpanReal i).neg_mem_iff
    refine ⟨sw ⁻¹' S, hSc.preimage sw.continuous, ?_, ?_⟩
    · intro y hy
      have hset : sw ⁻¹' ((Y' : Set _) \ S) = (Y : Set _) \ sw ⁻¹' S := by
        ext q
        change (sw q ∈ Y' ∧ sw q ∉ S) ↔ (q ∈ Y ∧ sw q ∉ S)
        rw [hSw q]
      rw [← hset, ← sw.preimage_closure]
      exact hSd ((hSw y).mpr hy)
    · intro y hy u₁ u₂ hy₁ hy₂ hn₁ hn₂ x₁ x₂ hx₁ hx₂
      let c₁ := (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + u₁)
      let c₂ := (famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂) + u₂)
      obtain rfl := (hExp₁ u₁ hy₁).2 x₁ hx₁ hn₁
      obtain rfl := (hExp₂ u₂ hy₂).2 x₂ hx₂ hn₂
      obtain ⟨z, hKill, hFix⟩ := hS (sw y) hy hy₂ hy₁
      refine ⟨-parameterConj F _ c₂ - c₁, 0, adelicCenterAdjoint ((famS).leviSmooth J) z, 1, 0,
        ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · change ((-parameterConj F _ c₂ - c₁) + c₁) + parameterConj F _ (0 + c₂) = 0
        rw [sub_add_cancel, zero_add, neg_add_cancel]
      · simpa only [LeviCentreActsBy, one_mul] using! hFix
      · rw [adelicCenterAdjoint_involutive, hZero]
        simpa only [LeviCentreActsBy, zero_mul] using! hKill

end Operators

set_option maxHeartbeats 8000000 in
/-- The spectral and exponent general-position conditions give vanishing of every
regularized value by the centre adjunction for the Levi pairing. -/
theorem eisensteinRegularizedPairingValueVanishing_of_exponentGeneralPosition_of_adjoint
    (hGP : RelativeEisensteinExponentGeneralPositionStatement)
    (hAdj : LeviRegularizedPairingCentreAdjointStatement) :
    EisensteinRegularizedPairingValueVanishingStatement := by
  classical
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hK hKpos N d rho hsmooth hcalc hClosed
    Kinf SQ S₁ S₂ h₁ h₂ hne J L₁ L₂ hL₁ hL₂ ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁
    t₂ E₂ D₂ hD₂ hmer₂ hreg₂ haut₂ n₁ n₂ e₁ e₂ Y
  let J₀ : Langlands.Global.StandardIndex F G i ν :=
    ⟨SQ.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 hα)⟩
  have hJ : J = J₀ := Subtype.ext (inter_eq_left.mpr J₀.property)
  have hne' (S : ArthurTruncation.StandardIndex hG hi ν) (hn : S ≠ SQ)
      (L : Langlands.Global.StandardIndex F G i ν) (hL : L.val = S.roots) (hLe : L ≤ J) : L < J := by
    apply lt_of_le_of_ne hLe
    intro eq
    apply hn
    apply Subtype.ext
    apply Finset.coe_injective
    exact hL.symm.trans (congrArg Subtype.val (eq.trans hJ))
  have hProper : L₁ < J ∨ L₂ < J :=
    hne.elim (fun h => Or.inl (hne' S₁ h L₁ rfl hL₁)) (fun h => Or.inr (hne' S₂ h L₂ rfl hL₂))
  obtain ⟨R₁, hR₁⟩ := hreg₁
  obtain ⟨R₂, hR₂⟩ := hreg₂
  have hReg₁ : ∃ R : ℝ, ∀ lam, t₁.IsIntrinsicRegularParameter hL₁ R lam →
      E₁ lam = t₁.relativeEisensteinSeries ((hK S₁).parameterTwist ψ₁ lam) := by
    refine ⟨R₁, fun lam hlam => (hR₁ lam ?_).2⟩
    simpa only [IsIntrinsicRegularParameter, t₁.parameterRestrict_intrinsicPresentation hL₁] using hlam
  have hReg₂ : ∃ R : ℝ, ∀ lam, t₂.IsIntrinsicRegularParameter hL₂ R lam →
      E₂ lam = t₂.relativeEisensteinSeries ((hK S₂).parameterTwist ψ₂ lam) := by
    refine ⟨R₂, fun lam hlam => (hR₂ lam ?_).2⟩
    simpa only [IsIntrinsicRegularParameter, t₂.parameterRestrict_intrinsicPresentation hL₂] using hlam
  obtain ⟨S, hSc, hSd, hS⟩ := exists_genericOperators_of_proper hG hi hν SQ (hK SQ) hJ hL₁ hL₂
    t₁ t₂ (hK S₁) (hK S₂) rho hsmooth hProper hClosed hKmax ψ₁ ψ₂ hψ₁ hψ₂
    E₁ D₁ E₂ D₂ hmer₁ hmer₂ hReg₁ hReg₂ e₁ e₂
  obtain ⟨Z, hZc, hZd, hZ⟩ := hGP F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos
    rho hsmooth hcalc hClosed SQ S₁ S₂ h₁ h₂ hne ψ₁ ψ₂ hψ₁ hψ₂
    t₁ E₁ D₁ hD₁ hmer₁ ⟨R₁, hR₁⟩ haut₁ t₂ E₂ D₂ hD₂ hmer₂ ⟨R₂, hR₂⟩ haut₂ n₁ n₂ e₁ e₂
  obtain ⟨c, hC⟩ := leviRegularizedPairingSpectralCriterion hG hi hν D hK₀ hK hρ hAdj hKmax hKpos
    rho hsmooth hClosed
  have hYc : IsClosed Y :=
    (equalAmbientParameterSubmodule i ν S₁.roots S₂.roots e₁ e₂).closed_of_finiteDimensional
  refine ⟨(Z ∪ S) ∪ Yᶜ, ?_, ?_, fun _ _ => ⟨c, ?_⟩⟩
  · rw [inter_union_distrib_left, inter_compl_self, union_empty, inter_union_distrib_left]
    exact hZc.union (hYc.inter hSc)
  · refine (subset_closure_diff_union hZc hZd hSd).trans (closure_mono ?_)
    rintro y ⟨hy, hyZ⟩
    exact ⟨hy, fun h => h.elim hyZ (fun h' => h' hy)⟩
  · intro y _ hy hy₁ hy₂ muM hμ m e β hβc hβs x₁ x₂ hx₁ hx₂ Tp hTp v hv
    by_cases hz : E₁ (imaginaryParameter F _ (e₁ y.1)) = 0 ∨ E₂ (imaginaryParameter F _ (e₂ y.2)) = 0
    · exact (leviRegularizedPairingZeroFactor hG hi D hK₀ hρ SQ.1 muM Tp e β x₁ x₂ _ _ hz 0 v).mp hv
    have hyY : y ∈ Y := by
      by_contra hn
      exact hy (Or.inr hn)
    obtain ⟨k, k', s, t, f, g, degree, hf, hg, hct, hct', hGood⟩ := hZ y hyY (fun h => hy (Or.inl (Or.inl h)))
    obtain ⟨a, b, z, s₁, s₂, hab, hs, hAct₁, hAct₂⟩ :=
      hS y (fun h => hy (Or.inl (Or.inr h))) hy₁ hy₂ (fun h => hz (Or.inl h))
        (fun h => hz (Or.inr h)) x₁ x₂ hx₁ hx₂
    have hJ' : (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finsetIndex SQ.1 = J₀ := hJ
    have hAut₁ := haut₁ (e₁ y.1) hy₁
    have hAut₂ := haut₂ (e₂ y.2) hy₂
    rw [hJ] at hAut₁ hAut₂
    simp only [hJ'] at hf hg hct hct' hGood
    exact hC SQ muM hμ m e β hβc hβs _ _ hAut₁ hAut₂ x₁ x₂ a b hab
      (centralCharacter_familyLevi hG hi hν SQ _ x₁ hx₁)
      (centralCharacter_familyLevi hG hi hν SQ _ x₂ hx₂) k k' degree s t f g
      hf hg hct hct' hGood z s₁ s₂ hs hAct₁ hAct₂ Tp hTp v hv

end Langlands.Global
