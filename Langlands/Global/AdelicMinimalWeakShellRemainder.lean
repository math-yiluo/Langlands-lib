import Langlands.Global.AdelicMinimalShellLeviModel
import Langlands.Global.AdelicWeakShellAveraging
import Langlands.Global.AdelicWeakShellTestFactors

/-! # Weak remainder data on the minimal characteristic shell -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "J" => fam.bot
local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Param" => ComplexCharacterParameter F P
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "Y" => LeftCosetSpace Γ
local notation "dY" => LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "QG" => NormOneRationalQuotient F G
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Q" => NormOneRationalQuotient F M
local notation "dm" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "b[" y "]" => fam.relativeParabolicSplitPoint J ((e).symm y)
local notation "hP" => fam.isIwasawaCompact_index hK J

private local instance minimalRemainderLeviAffineHom : IsAffineHom (M).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance minimalRemainderLeviAffine : IsAffine (M).X.left := fam.affineM J
private local instance minimalRemainderLeviFiniteType : LocallyOfFiniteType (M).X.hom := fam.finiteTypeM J
private local instance minimalRemainderQuotientBorel : BorelSpace Y :=
  LeftCosetSpace.discreteQuotientBorelSpace Γ (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))

private theorem minimalParabolicInvariant {f : A → ℂ}
    (hf : fam.IsAutomorphicOn hsmooth Kinf rho J f) (q : Γ) (g : H) :
    f (q.val * g).val = f g.val := by
  obtain ⟨_, _, ⟨w, rfl⟩, rfl⟩ := q
  have hw : map F P G (fam.p J) (rational F P w) ∈ rationalImage F (fam.p J) := ⟨w, rfl⟩
  exact hf.1 _ (rationalImage_le_parabolicQuotientSubgroup (fam.p J) (fam.iU J) (fam.l J)
    (fam.isCompatible J).levi (fam.isUnipotentRadical J) hw) g.val

/-- An exact twist sum for the first weak constant term, its normalized pairing
expansion with the second weak term, and the four pointwise shell estimates give
weak remainder data on the minimal characteristic shell. -/
def MinimalWeakShellRemainderStatement : Prop :=
  IsRationalCovering C →
  IsMaximalCompactSubgroup F M (K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom) →
  ∀ (vol : Idx → ℝ), fam.IsTruncationHaarWeight hK vol →
  ∀ {n m : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) (U : (Fin n → ℝ) → A → ℂ) (V₀ : A → ℂ),
    (∀ x, IsLeftInvariantUnder F G (rationalSubgroup F G) (U x)) →
    IsLeftInvariantUnder F G (rationalSubgroup F G) V₀ →
  ∀ (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I),
    (∀ x, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (U x) V₀ (data x)) →
    (∀ x χ (s : Finset Param) (v : Param → A → ℂ),
      fam.IsWeakConstantTerm hsmooth Kinf rho J (U x) χ →
      fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hP χ s v →
      χ = ∑ lam ∈ s, (hP).parameterTwist (v lam) lam) →
  ∀ Rg : ℝ,
    (∀ δ > (0 : ℝ), ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ →
      ∃ (Mb ε : ℝ) (p : ℕ), 0 < Mb ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ χ χΦ : A → ℂ,
        fam.IsWeakConstantTerm hsmooth Kinf rho J (U x) χ →
        fam.IsWeakConstantTerm hsmooth Kinf rho J V₀ χΦ →
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter Rg (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
        ‖U x g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
        ‖V₀ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
        ‖U x g.val - χ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(ε * ‖t‖))) ∧
        ‖V₀ g.val - χΦ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(ε * ‖t‖)))) →
    ∃ Rm : ℝ, ∀ δ > (0 : ℝ), ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ →
      fam.HasWeakShellRemainderData hK C eT J T₀ Rm vol
        (fun x q => U x (Quotient.out q : H).val) (fun q => V₀ (Quotient.out q : H).val) data δ B₀

set_option maxHeartbeats 6000000 in
theorem minimalWeakShellRemainder : fam.MinimalWeakShellRemainderStatement hK C T₀ rho hsmooth hcalc := by
  classical
  intro hCov hMaxM vol hvol n m eT U V₀ hU hV data hData hExact Rg hBounds
  let : Fintype Δ := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  let R₁ := ∑ α : Δ, |eval fam.T α.val T₀|
  let Rm := max Rg R₁
  have hT₀ (α : characterLattice fam.T) (hα : α ∈ Δ) : eval fam.T α T₀ ≤ Rm :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun β _ => abs_nonneg (eval fam.T β.val T₀))
      (Finset.mem_univ (⟨α, hα⟩ : Δ))).trans (le_max_right _ _))
  choose χ χΦ w u hχ hχΦ hTwist hPair using fun x => hData x J
  let ψ := χΦ (0 : Fin n → ℝ)
  have hψ := hχΦ (0 : Fin n → ℝ)
  have hψEq (x : Fin n → ℝ) : χΦ x = ψ := (hχΦ x).unique hψ
  let U₀ (x : Fin n → ℝ) : Y → ℂ := LeftCosetSpace.lift Γ (fun g : H => χ x g.val)
    (fam.minimalParabolicInvariant rho hsmooth (hχ x).isAutomorphicOn)
  let Ψ₀ : Y → ℂ := LeftCosetSpace.lift Γ (fun g : H => ψ g.val)
    (fam.minimalParabolicInvariant rho hsmooth hψ.isAutomorphicOn)
  have hu₀mk (x : Fin n → ℝ) (g : H) : U₀ x (LeftCosetSpace.mk Γ g) = χ x g.val := rfl
  have hv₀mk (g : H) : Ψ₀ (LeftCosetSpace.mk Γ g) = ψ g.val := rfl
  have hu₀ (x : Fin n → ℝ) : Continuous (U₀ x) := LeftCosetSpace.continuous_lift _ _ _
    ((hχ x).isAutomorphicOn.2.1.1.comp continuous_subtype_val)
  have hv₀ : Continuous Ψ₀ := LeftCosetSpace.continuous_lift _ _ _
    (hψ.isAutomorphicOn.2.1.1.comp continuous_subtype_val)
  have hOut {f : A → ℂ} (hf : IsLeftInvariantUnder F G (rationalSubgroup F G) f) (g : H) :
      f ((LeftCosetSpace.mk ΓG g).out : H).val = f g.val :=
    LeftCosetSpace.apply_out_mk ΓG (f := fun z : H => f z.val)
      (fun r hr z => hf r.val (rationalNormOneSubgroupInclusion F G ⟨r, hr⟩).property z.val) g
  let f (x : Fin n → ℝ) (z : Y) := U₀ x z * star (Ψ₀ z)
  let ω (x : Fin n → ℝ) (y : X) (k : K) := ∫ q,
    fam.normalizedCharacteristicShellLeviFunction J hK (f x) ((e).symm y) k q ∂dm
  have hf (x : Fin n → ℝ) : Continuous (f x) := (hu₀ x).mul hv₀.star
  have hOne (g : A → ℂ) : fam.centralTranslate 1 g = g := by
    funext a
    simp [centralTranslate, centralPoint]
  have hPairVal (x : Fin n → ℝ) (y : X) :
      fam.normalizedPairing K hK.isCompact J b[y] (χ x) ψ = (data x J).eval y := by
    have he := (IsNormalizedPairingExpansion.sum_splitPoint fam (hPair x) y).2
    rw [hExact x (χ x) (w x) (u x) (hχ x) (hTwist x)]
    simpa only [hOne, hψEq x] using he
  have hEval (x : Fin n → ℝ) (y : X) :
      (∫ z : K × Q, fam.normalizedCharacteristicShellLeviFunction J hK (f x)
        ((e).symm y) z.1 z.2 ∂((dk).prod dm)) = (data x J).eval y := by
    have hsplit : map F P G (fam.p J) b[y] = fam.relativeSplitPoint J ((e).symm y) :=
      fam.map_relativeParabolicSplitPoint J y
    have hfun (z : K × Q) : fam.normalizedCharacteristicShellLeviFunction J hK (f x) ((e).symm y) z.1 z.2 =
        (fam.halfModulus J b[y] ^ 2)⁻¹ * fam.squareIntegrablePairingIntegrand K J b[y] (χ x) ψ z := by
      let m := (z.2.out : normOneSubgroup F M)
      have hz : fam.characteristicShellLeviCoordinates J hK ((e).symm y) z.1 z.2 =
          fam.characteristicShellCoordinates J hK ((1, (((e).symm y), m)), z.1) := by
        conv_lhs => rw [← Quotient.out_eq z.2]
        exact fam.characteristicShellLeviCoordinates_mk J hK ((e).symm y) z.1 m
      rw [normalizedCharacteristicShellLeviFunction, hz, characteristicShellCoordinates_eq_mk]
      simp only [f, m, hu₀mk, hv₀mk, characteristicShellRepresentative_val, OneMemClass.coe_one, one_mul,
        squareIntegrablePairingIntegrand, hsplit, map_comp_apply_of_hom, Complex.star_def]
    simp_rw [hfun, integral_const_mul]
    exact hPairVal x y
  refine ⟨Rm, fun δ hδ B₀ hB₀ => ?_⟩
  obtain ⟨M₀, ε, p, hM, hε, hPt⟩ := hBounds δ hδ B₀ hB₀
  have hPoints (x : Fin n → ℝ) (hx : x ∈ B₀) (t : Fin m → ℝ) (ht : t ∈ fam.truncationSector eT δ)
      (s : Fin m → ℝ) (hs : s ∈ fam.truncationSector eT δ)
      (hR : fam.IsRegularTruncationParameter Rm (eT.symm t)) (hst : ‖s‖ ≤ ‖t‖) :=
    hPt x hx (χ x) ψ (hχ x) hψ t ht s hs ⟨hR.1, fun α hα => (le_max_left Rg R₁).trans (hR.2 α hα)⟩ hst
  refine fam.weakShellRemainderData_of_leviModel J hK C hCov hMaxM hvol T₀ Rm hT₀ eT
    (fun x (q : QG) => U x (Quotient.out q : H).val) (fun q => V₀ (Quotient.out q : H).val)
    data δ hδ.le B₀ U₀ Ψ₀ (fun x => (hu₀ x).measurable) hv₀.measurable
    ⟨M₀, ε, p, hM, hε, ?_⟩ ?_
  · intro x hx t ht s hs hR hst g hg
    rw [hOut (hU x), hOut hV, hu₀mk, hv₀mk]
    exact hPoints x hx t ht s hs hR hst g hg
  refine ⟨?_, ?_, fun x _ _ y k => ω x y k, 0, 1, le_rfl, one_pos, ?_⟩
  · intro x r b m k
    exact fam.characteristicShellCoordinates_radical_invariant J hK (χ x)
      (fun u' g => (hχ x).isAutomorphicOn.1 _ (Subgroup.mem_sup_left ⟨u', rfl⟩) g) (U₀ x) (hu₀mk x) r b m k
  · intro r b m k
    exact fam.characteristicShellCoordinates_radical_invariant J hK ψ
      (fun u' g => hψ.isAutomorphicOn.1 _ (Subgroup.mem_sup_left ⟨u', rfl⟩) g) Ψ₀ hv₀mk r b m k
  intro x hx t ht s hs hR hst
  obtain ⟨_, _, _, hInt⟩ := fam.characteristicShellErrorIntegral_of_onPoints J hK C eT hCov T₀
  let L := M₀ * (1 + ‖t‖) ^ p + M₀
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hi : IntegrableOn (f x) (fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)) dY := by
    refine (hInt (eT.symm t) (eT.symm s) (f x) (hf x).measurable (L ^ 2) (sq_nonneg _) fun g hg => ?_).1
    let h := ‖fam.minimalShellHalfModulus hK g.val‖
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hPoints x hx t ht s hs hR hst g hg
    have hExp : Real.exp (-(ε * ‖t‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (norm_nonneg t)))
    have hMExp : M₀ * Real.exp (-(ε * ‖t‖)) ≤ M₀ := mul_le_of_le_one_right hM.le hExp
    have hUG : ‖χ x g.val‖ ≤ h * L := by
      have he := norm_sub_le_norm_sub_add_norm_sub (χ x g.val) (U x g.val) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at he
      calc
        _ ≤ _ := he
        _ ≤ h * (M₀ * Real.exp (-(ε * ‖t‖))) + h * (M₀ * (1 + ‖t‖) ^ p) := add_le_add h₃ h₁
        _ ≤ h * M₀ + h * (M₀ * (1 + ‖t‖) ^ p) :=
          add_le_add (mul_le_mul_of_nonneg_left hMExp (norm_nonneg _)) le_rfl
        _ = _ := by dsimp only [L]; ring
    have hVG : ‖ψ g.val‖ ≤ h * L := by
      have he := norm_sub_le_norm_sub_add_norm_sub (ψ g.val) (V₀ g.val) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at he
      calc
        _ ≤ _ := he
        _ ≤ h * (M₀ * Real.exp (-(ε * ‖t‖))) + h * (M₀ * (1 + ‖t‖) ^ p) := add_le_add h₄ h₂
        _ ≤ h * M₀ + h * (M₀ * (1 + ‖t‖) ^ p) :=
          add_le_add (mul_le_mul_of_nonneg_left hMExp (norm_nonneg _)) le_rfl
        _ = _ := by dsimp only [L]; ring
    simp only [f, hu₀mk, hv₀mk, norm_mul, norm_star]
    exact (mul_le_mul hUG hVG (norm_nonneg _) (mul_nonneg (norm_nonneg _) hL)).trans_eq (by ring)
  obtain ⟨hIn, hOut, hModel⟩ := fam.minimalShellLeviModelIntegrals hK (hf x) (data x J)
    (eT.symm t) (eT.symm s) hR.1 (hEval x)
  refine ⟨hi, hIn, hOut, fun y hy k => ?_, ?_⟩
  · simp only [fam.characteristicLeviHeightRegion_bot_eq_univ hK, setIntegral_univ, ω, f, sub_self,
      norm_zero, zero_mul, le_refl]
  · have hI : ∀ I : {I : Idx // I ≤ J}, I = ⟨J, le_rfl⟩ :=
      fun I => Subtype.ext (le_antisymm I.property (Set.empty_subset _))
    rw [finsum_eq_single _ ⟨J, le_rfl⟩ (fun I hI' => (hI' (hI I)).elim)]
    exact congrArg (fun z : ℂ => (vol J : ℂ) * z) hModel

end Langlands.Global.StandardParabolicFamily
