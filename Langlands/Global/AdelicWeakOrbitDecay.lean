import Langlands.Global.AdelicSiegelRelativeStrict
import Langlands.Global.AdelicSiegelRayDecay
import Langlands.Global.AdelicSiegelMaximalRemainder
import Langlands.Global.AdelicWeakConstantTermAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Chamber decay of an ordinary unitary vector in a weak-term orbit -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj NNReal Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions RepresentationGrowth HarishChandraSchwartz

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G
local notation "Torus" => intrinsicSubgroup F T₀
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "σ" => (fun a : Torus => 1 + Real.log (adelicHeight F G rho (aG a)))
local notation "rootLog" => (fun (a : Torus) (β : characterLattice fam.T) =>
  characterLog F T₀.toGrp (Subtype.val a) (j ≫ β))

private theorem relativeCharacterDecay_eq_exp_log (α : characterLattice fam.T) (a : Torus) :
    relativeCharacterDecay j α a =
      Real.exp (-(1 / (Module.finrank ℚ F : ℝ)) * rootLog a α) := by
  have hp : 0 < ((normCharacter F T₀ (j ≫ α) a : ℝ≥0) : ℝ) := by
    exact_mod_cast (normCharacter F T₀ (j ≫ α) a).ne_zero.bot_lt
  have hLog : rootLog a α = Real.log ((normCharacter F T₀ (j ≫ α) a : ℝ≥0) : ℝ) := by
    exact characterLog_eq_log_characterValue F T₀ (j ≫ α) a.val
  rw [relativeCharacterDecay, Real.rpow_def_of_pos hp, hLog]
  congr 1
  ring

/-- At any root in the Levi index, a unitary ordinary eigenvector in a weak-term orbit
has exponential decay relative to the square root of the Siegel modulus when the
smaller weak term along that root vanishes. -/
theorem exists_siegelRootDecay_weakOrbit
    (hAut : AdelicStandardConstantTermAutomorphyStatement)
    (hDec : AdelicAutomorphicExponentDecompositionStatement)
    (hSiegel : LogSquareIntegrableSiegelDerivativeBoundsStatement)
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho)
    {K : Subgroup A} (hK : IsMaximalCompactSubgroup F G K) (hIwa : IsIwasawaCompact (fam.p fam.bot) K)
    {hcalc : AdelicDifferentialCommutator F G hsmooth} {f ψ w : A → ℂ}
    (hf : IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc f)
    (J : Idx) (α : J.val)
    (hψ : fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J f ψ)
    (hLower : fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho
      (fam.removeSimpleRoot J α.val) f 0)
    (hw : w ∈ fam.splitComponentOrbitSpan J ψ)
    {lam : ComplexCharacterParameter F (fam.P J)} (hLam : parameterRealPart F (fam.P J) lam = 0)
    (hEig : ∀ a : fam.positiveSplitComponent J, fam.splitComponentRepresentation J a w =
      parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val • w)
    (t : ℝ≥0ˣ) (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Torus), a ∈ chamber t → 0 ≤ rootLog a α.val → ∀ x ∈ Ω,
        ∀ L : ℝ, 0 ≤ L → (∀ β ∈ Δ, rootLog a β ≤ L) →
        ‖w (aG a * x)‖ ≤ C * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) := by
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Q := fam.removeSimpleRoot J α.val
  let M := fam.omitSimpleRoot α.val
  let root : Δ := ⟨α.val, J.property α.property⟩
  have hQJ : Q ≤ J := (fam.removeSimpleRoot_lt J α.property).le
  have hTop : fam.IsAutomorphicOn hsmooth Kinf rho fam.top f := (fam.isWeakConstantTerm_top hf).isAutomorphicOn
  have hCTAut (P : Idx) : fam.IsAutomorphicOn hsmooth Kinf rho P (fam.constantTerm P f) :=
    hAut F G fam.connectedReductive K rho hsmooth hK hrho fam hIwa P fam.top (fam.le_top P) f hTop
  have hWAut := fam.isAutomorphicOn_of_mem_splitComponentOrbitSpan J hψ.isAutomorphicOn hw
  have hInvW : fam.IsRadicalInvariant J w :=
    (fam.mem_radicalIntegrableSubmodule_of_automorphicOn hsmooth Kinf rho le_rfl le_rfl hWAut).1
  have hQWeak : fam.IsWeakConstantTerm hsmooth Kinf rho Q w 0 := by
    have hW := isWeakConstantTerm_of_nested_automorphy hAut hDec hK hrho fam hIwa hQJ hf hψ hLower
    obtain ⟨shift, hShift⟩ := (fam.mem_splitComponentOrbitSpan_iff_exists_shift J ψ w).mp hw
    rw [← hShift]
    simpa only [map_zero] using hW.shiftAlgHom_of_le fam hQJ hψ.isAutomorphicOn shift
  obtain ⟨s, c, hQDec, hQZero⟩ := hQWeak
  have hwRaw := fam.splitComponentOrbitSpan_le_of_mem J hψ.mem_splitComponentOrbitSpan hw
  have hfGrow := fam.hasSiegelChamberGrowth_of_logSquareIntegrable j rho hSiegel hsetup hN hrho hK hIwa hf
  have hCTGrow (P : Idx) : fam.HasSiegelChamberGrowth j rho (fam.constantTerm P f) :=
    fam.hasSiegelChamberGrowth_constantTerm j rho hsetup hrho P hfGrow hf.1.1
  have hQGrow : fam.HasSiegelChamberGrowth j rho (fam.constantTerm Q w) := by
    have hOrbit := fam.constantTerm_mem_splitComponentOrbitSpan hQJ (hCTAut J) hwRaw
    let fC : ContinuousRationalFunctions F G := ⟨⟨f, fun u x => hf.1.1 _ ⟨u, rfl⟩ x⟩, hf.1.2.1.1⟩
    have hC : fam.constantTerm Q (fam.constantTerm J f) = fam.constantTerm Q f := by
      have hI : fam.interIndex Q J = Q := Subtype.ext (Set.inter_eq_left.mpr hQJ)
      exact (fam.constantTerm_constantTerm Q J fC).trans (by rw [hI]; rfl)
    rw [hC] at hOrbit
    exact fam.hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan j rho hN Q (hCTGrow Q) hOrbit
  obtain ⟨r, hOff, hPos, hr, hSplit⟩ := fam.exists_siegelFundamentalRays j hsetup
  have hαQ : α.val ∉ Q.val := fun h => h.2.2 rfl
  obtain ⟨b, hb⟩ := hSplit Q root hαQ
  have hStrict := fam.norm_parameterPower_lt_one_on_relativeSiegelRay standardNestedHalfModulusCompatibility
    j hsetup rho hN hsmooth Kinf J α (r root) (hr root) (hPos root).ne' b hb hLam hInvW hEig
    hQGrow hQDec hQZero.symm
  obtain ⟨ε₁, hε₁, m₁, C₁, hC₁, hRay⟩ := fam.exists_siegelChamberRayDecay_of_exponentDecomposition
    j rho standardNestedHalfModulusCompatibility hsetup hN Q hQDec hQGrow root (r root) (hr root) (hPos root)
    (fun β hβ hn => hOff root ⟨β, hβ⟩ (fun he => hn (congrArg Subtype.val he))) b hb hStrict t Ω hΩ
  obtain ⟨m₂, C₂, hC₂, hRest⟩ := fam.hasWeightedSiegelChamberGrowth_relativeRemainder
    j rho hsmooth J hSiegel hsetup hN hrho hK hIwa hf (hCTAut J) hwRaw α (hCTAut M) t Ω hΩ
  obtain ⟨V, hV, hH⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hsetup hN t
  let ε₂ : ℝ := 1 / (Module.finrank ℚ F : ℝ)
  have hε₂ : 0 < ε₂ := one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  let ε := min ε₁ ε₂
  let C := C₁ + C₂ * V ^ m₂
  let m := max m₁ m₂
  refine ⟨ε, lt_min hε₁ hε₂, m, C, add_nonneg hC₁ (mul_nonneg hC₂ (pow_nonneg hV _)), ?_⟩
  intro a ha hRoot x hx L hL hUpper
  have hExp₁ : Real.exp (-ε₁ * rootLog a α.val) ≤ Real.exp (-ε * rootLog a α.val) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hRoot)
  have hExp₂ : Real.exp (-ε₂ * rootLog a α.val) ≤ Real.exp (-ε * rootLog a α.val) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hRoot)
  have hL₁ : 1 ≤ 1 + L := by linarith
  have hA₀ : 0 ≤ σ a := by dsimp only; linarith [Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a))]
  have h₁ : ‖fam.constantTerm Q w (aG a * x)‖ ≤
      C₁ * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) :=
    (hRay a ha x hx L hL hUpper).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (le_max_left _ _))
        (mul_nonneg hC₁ (Real.sqrt_nonneg _))) hExp₁
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg hC₁ (Real.sqrt_nonneg _))
        (pow_nonneg (le_trans zero_le_one hL₁) _)))
  have h₂ : ‖(w - fam.constantTerm Q w) (aG a * x)‖ ≤
      (C₂ * V ^ m₂) * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) := by
    have hBound := hRest a ha x hx
    change ‖(w - fam.constantTerm Q w) (aG a * x)‖ ≤
      C₂ * (Real.sqrt (δ a) * relativeCharacterDecay j α.val a) * (σ a) ^ m₂ at hBound
    rw [fam.relativeCharacterDecay_eq_exp_log j α.val a] at hBound
    calc
      _ ≤ C₂ * (Real.sqrt (δ a) * Real.exp (-ε₂ * rootLog a α.val)) * (V * (1 + L)) ^ m₂ :=
        hBound.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA₀ (hH a ha L hL hUpper) _)
          (mul_nonneg hC₂ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)))
      _ = (C₂ * V ^ m₂) * Real.sqrt (δ a) * (1 + L) ^ m₂ * Real.exp (-ε₂ * rootLog a α.val) := by
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (le_max_right _ _))
          (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hV _)) (Real.sqrt_nonneg _))) hExp₂
        (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hV _)) (Real.sqrt_nonneg _))
          (pow_nonneg (le_trans zero_le_one hL₁) _))
  have hSum : w = fam.constantTerm Q w + (w - fam.constantTerm Q w) := by abel
  conv_lhs => rw [hSum]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by dsimp only [C]; rw [add_mul, add_mul, add_mul])

private theorem poly_mul_exp_neg_le (B ε x : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hx : 0 ≤ x) (p : ℕ) :
    (1 + B + x) ^ p * Real.exp (-ε * x) ≤
      ((Nat.factorial p : ℝ) / ε ^ p) * Real.exp (ε * (1 + B)) := by
  let y := 1 + B + x
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hd : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hp := (div_le_iff₀ hd).mp (Real.pow_div_factorial_le_exp (ε * y) (mul_nonneg hε.le hy) p)
  have he : Real.exp (ε * y) * Real.exp (-ε * x) = Real.exp (ε * (1 + B)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [y]
    ring
  calc
    y ^ p * Real.exp (-ε * x) = ((ε * y) ^ p / ε ^ p) * Real.exp (-ε * x) := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_pos hε _).ne']
    _ ≤ (Real.exp (ε * y) * (Nat.factorial p : ℝ) / ε ^ p) * Real.exp (-ε * x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (pow_nonneg hε.le _)) (Real.exp_pos _).le
    _ = _ := by rw [← he]; ring

/-- On the part of the ambient chamber where the complementary root logarithms are bounded
above, the ordinary unitary eigenvector has the square-root Siegel majorant with every inverse
logarithmic power. -/
theorem exists_siegelLogDecay_weakOrbit
    (hAut : AdelicStandardConstantTermAutomorphyStatement)
    (hDec : AdelicAutomorphicExponentDecompositionStatement)
    (hSiegel : LogSquareIntegrableSiegelDerivativeBoundsStatement)
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho)
    {K : Subgroup A} (hK : IsMaximalCompactSubgroup F G K) (hIwa : IsIwasawaCompact (fam.p fam.bot) K)
    {hcalc : AdelicDifferentialCommutator F G hsmooth} {f ψ w : A → ℂ}
    (hf : IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc f)
    (J : Idx)
    (hψ : fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J f ψ)
    (hLower : ∀ Q : Idx, Q < J →
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q f 0)
    (hw : w ∈ fam.splitComponentOrbitSpan J ψ)
    {lam : ComplexCharacterParameter F (fam.P J)} (hLam : parameterRealPart F (fam.P J) lam = 0)
    (hEig : ∀ a : fam.positiveSplitComponent J, fam.splitComponentRepresentation J a w =
      parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val • w)
    (t : ℝ≥0ˣ) (Ω : Set A) (hΩ : IsCompact Ω) (B : ℝ) (hB : 0 ≤ B) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ chamber t, (∀ β ∈ Δ \ J.val, rootLog a β ≤ B) →
      ∀ x ∈ Ω, ‖w (aG a * x)‖ * (σ a) ^ p ≤ C * Real.sqrt (δ a) := by
  classical
  have hFin := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  let : Fintype J.val := (hFin.subset J.property).fintype
  choose ε hε m C hC hRay using fun α : J.val =>
    fam.exists_siegelRootDecay_weakOrbit j rho hsmooth hAut hDec hSiegel hsetup hN hrho hK hIwa hf
      J α hψ (hLower _ (fam.removeSimpleRoot_lt J α.property)) hw hLam hEig t Ω hΩ
  obtain ⟨V, hV, hVbound⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hsetup hN t
  have hCTGrowth := fam.hasSiegelChamberGrowth_constantTerm j rho hsetup hrho J
    (fam.hasSiegelChamberGrowth_of_logSquareIntegrable j rho hSiegel hsetup hN hrho hK hIwa hf) hf.1.1
  obtain ⟨m₀, C₀, hC₀, hBase⟩ := fam.hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan j rho hN J
    hCTGrowth (fam.splitComponentOrbitSpan_le_of_mem J hψ.mem_splitComponentOrbitSpan hw) t Ω hΩ
  let base := C₀ * (V * (1 + B)) ^ (m₀ + p)
  let tail (α : J.val) := C α * V ^ p * ((Nat.factorial (m α + p) : ℝ) / ε α ^ (m α + p)) *
    Real.exp (ε α * (1 + B))
  have hBase₀ : 0 ≤ base := mul_nonneg hC₀ (pow_nonneg (mul_nonneg hV (by linarith)) _)
  have hTail₀ (α : J.val) : 0 ≤ tail α :=
    mul_nonneg (mul_nonneg (mul_nonneg (hC α) (pow_nonneg hV _))
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hε α).le _))) (Real.exp_pos _).le
  let D := base + ∑ α, tail α
  have hD : 0 ≤ D := add_nonneg hBase₀ (Finset.sum_nonneg (fun α _ => hTail₀ α))
  refine ⟨D, hD, fun a ha hOutside x hx => ?_⟩
  let v : Option J.val → ℝ := fun α => α.elim 0 (fun β => rootLog a β.val)
  obtain ⟨r, _, hMax⟩ := Finset.exists_max_image Finset.univ v ⟨none, Finset.mem_univ _⟩
  have hr : 0 ≤ v r := hMax none (Finset.mem_univ _)
  have hUpper : ∀ β ∈ Δ, rootLog a β ≤ B + v r := by
    intro β hβ
    by_cases hIn : β ∈ J.val
    · exact (hMax (some ⟨β, hIn⟩) (Finset.mem_univ _)).trans (le_add_of_nonneg_left hB)
    · exact (hOutside β ⟨hβ, hIn⟩).trans (le_add_of_nonneg_right hr)
  have hσ₀ : 0 ≤ σ a := by dsimp only; linarith [Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a))]
  have hBound := hVbound a ha (B + v r) (add_nonneg hB hr) hUpper
  cases r with
  | none =>
    have hH : σ a ≤ V * (1 + B) := by simpa only [v, Option.elim_none, add_zero] using hBound
    calc
      _ ≤ C₀ * Real.sqrt (δ a) * (σ a) ^ m₀ * (σ a) ^ p :=
        mul_le_mul_of_nonneg_right (hBase a ha x hx) (pow_nonneg hσ₀ _)
      _ = C₀ * Real.sqrt (δ a) * (σ a) ^ (m₀ + p) := by rw [pow_add, mul_assoc]
      _ ≤ C₀ * Real.sqrt (δ a) * (V * (1 + B)) ^ (m₀ + p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₀ hH _) (mul_nonneg hC₀ (Real.sqrt_nonneg _))
      _ = base * Real.sqrt (δ a) := by dsimp only [base]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun α _ => hTail₀ α))) (Real.sqrt_nonneg _)
  | some α =>
    let s := rootLog a α.val
    have hs : 0 ≤ s := hr
    have hL : 0 ≤ B + s := add_nonneg hB hs
    have hPoly := poly_mul_exp_neg_le B (ε α) s hB (hε α) hs (m α + p)
    have hCoeff : tail α ≤ D :=
      (Finset.single_le_sum (f := tail) (fun α _ => hTail₀ α) (Finset.mem_univ α)).trans
        (le_add_of_nonneg_left hBase₀)
    calc
      _ ≤ (C α * Real.sqrt (δ a) * (1 + (B + s)) ^ m α * Real.exp (-ε α * s)) *
          (V * (1 + (B + s))) ^ p :=
        mul_le_mul (hRay α a ha hs x hx (B + s) hL hUpper) (pow_le_pow_left₀ hσ₀ hBound _)
          (pow_nonneg hσ₀ _) (mul_nonneg
            (mul_nonneg (mul_nonneg (hC α) (Real.sqrt_nonneg _)) (pow_nonneg (by linarith) _))
            (Real.exp_pos _).le)
      _ = C α * V ^ p * Real.sqrt (δ a) * ((1 + B + s) ^ (m α + p) * Real.exp (-ε α * s)) := by
        rw [mul_pow, pow_add, add_assoc 1 B s]
        ring
      _ ≤ C α * V ^ p * Real.sqrt (δ a) *
          ((Nat.factorial (m α + p) : ℝ) / ε α ^ (m α + p) * Real.exp (ε α * (1 + B))) :=
        mul_le_mul_of_nonneg_left hPoly
          (mul_nonneg (mul_nonneg (hC α) (pow_nonneg hV _)) (Real.sqrt_nonneg _))
      _ = tail α * Real.sqrt (δ a) := by dsimp only [tail]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (Real.sqrt_nonneg _)

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions RepresentationGrowth

/-- When all strictly smaller weak terms vanish, an ordinary unitary-normalized
eigenvector in the weak-term orbit has every logarithmic decay power on the part
of the ambient chamber with bounded complementary root logs. -/
def AdelicWeakOrbitDecayStatement : Prop :=
  AdelicStandardConstantTermAutomorphyStatement →
  AdelicAutomorphicExponentDecompositionStatement →
  LogSquareIntegrableSiegelDerivativeBoundsStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G)
    (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
    IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
      (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p fam.bot) K →
    ∀ (f : AdelicGroupPoints F G → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc f →
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    ∀ (J : StandardIndex F G fam.i fam.ν) (ψ w : AdelicGroupPoints F G → ℂ),
    fam.IsWeakConstantTerm hsmooth Kinf rho J f ψ →
    (∀ Q : StandardIndex F G fam.i fam.ν, Q < J → fam.IsWeakConstantTerm hsmooth Kinf rho Q f 0) →
    w ∈ fam.splitComponentOrbitSpan J ψ →
    ∀ lam : ComplexCharacterParameter F (fam.P J), parameterRealPart F (fam.P J) lam = 0 →
    (∀ b : fam.positiveSplitComponent J, fam.splitComponentRepresentation J b w =
      parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) b.val • w) →
    ∀ (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G)), IsCompact Ω → ∀ B : ℝ, 0 ≤ B →
    ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t,
        (∀ β ∈ simpleRelativeRoots fam.i fam.ν \ J.val, characterLog F T₀.toGrp a.val (j ≫ β) ≤ B) →
      ∀ x ∈ Ω,
        let aG := positiveMap F G fam.T fam.i T₀ j a
        ‖w (aG * x)‖ * (1 + Real.log (adelicHeight F G rho aG)) ^ p ≤
          C * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a)

theorem adelicWeakOrbitDecay : AdelicWeakOrbitDecayStatement := by
  intro hAut hDec hSiegel F _ _ G _ _ _ fam T₀ j hsetup N d rho hN hrho hsmooth hcalc K hK hIwa f hf Kinf
    J ψ w hψ hLower hw lam hunit hEig t Ω hΩ B hB p
  exact fam.exists_siegelLogDecay_weakOrbit j rho hsmooth hAut hDec hSiegel hsetup hN hrho
    hK hIwa hf J hψ hLower hw hunit hEig t Ω hΩ B hB p

end Langlands.Global
