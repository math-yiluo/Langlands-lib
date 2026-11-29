import Langlands.Global.AdelicSiegelRelativeStrict
import Langlands.Global.AdelicSiegelRayDecay
import Langlands.Global.AdelicSiegelMaximalRemainder
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicParabolicConstantTermAutomorphy
import Langlands.Global.AdelicParabolicCuspidalVanishingReduction
import Langlands.Global.AdelicConstantTermComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Ambient chamber decay of square-integrable inducing forms from growth and strictness

Let `φ` be an automorphic function on the parabolic quotient of a standard parabolic `P_J` that is
split-component equivariant (`φ(a g) = δ_P(a)^{1/2} φ(g)` on `A_M`). For each `α ∈ J` write
`Q = J ∖ α`. `hasSiegelLogDecayAlongLevi_of_weakTermVanishing` derives the ambient chamber decay
`HasSiegelLogDecayAlongLevi` of `φ` from three inputs:

- the weak constant term of `φ` along every `P_Q` vanishes;
- `φ` has Siegel chamber growth;
- every remainder `φ - C_Q φ` has the weighted one-root bound
  `δ^{1/2} · relativeCharacterDecay α`.

The proof follows the ray-decay and remainder method of the Library's modules
`AdelicSiegelRayDecay`, `AdelicSiegelRelativeStrict` and `AdelicSiegelMaximalRemainder`. Along each
fundamental ray of `α`, the exponents of `C_Q φ`, normalized by the half modulus, are strictly
subunitary (`norm_parameterPower_lt_one_on_relativeSiegelRay`). On the part of the chamber where
`log|α| ≥ 0`, this bounds `C_Q φ` by a constant times `δ^{1/2} (1 + L)^m e^{-ε log|α|}`, where
`ε > 0` and `L` bounds the simple-root logarithms. The ordinary constant term `C_Q φ` itself need
not decay: only its quotient by `δ^{1/2}` does. The assumed weighted bound gives an estimate of the
same form for the remainder `φ - C_Q φ`. Relative to `δ^{1/2}`, the exponential decay in the
largest logarithm of a simple root of `J` absorbs every power of the logarithmic height when the
other simple-root logarithms are bounded. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj NNReal Topology Pointwise

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions RepresentationGrowth AdelicSubgroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G
local notation "Torus" => intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "H" => adelicHeight F G rho
local notation "rad(" J ")" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)

/-- Probability averaging along a standard unipotent radical preserves the logarithmic Siegel
chamber bound of a function left invariant under the rational points of that radical. -/
theorem hasSiegelChamberGrowth_constantTerm_of_radicalInvariant
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hρ : IsClosedSubgroup rho)
    (J : StandardIndex F G fam.i fam.ν) {f : A → ℂ}
    (hf : fam.HasSiegelChamberGrowth j rho f)
    (hInv : ∀ q ∈ rationalImage F (fam.iU J ≫ fam.p J), ∀ g, f (q * g) = f g) :
    fam.HasSiegelChamberGrowth j rho (fam.constantTerm J f) := by
  intro t Ω hΩ
  let U₀ := Standard.unipotentScheme fam.i fam.ν ∅
  let i₀ := Standard.unipotentHom fam.i fam.ν ∅
  have h₀ := Standard.isClosedSubgroup_unipotentHom fam.i fam.ν ∅
  have : IsAffine U₀.X.left := isAffine_left_of_isClosedSubgroup F i₀ h₀
  let V := adelicPoints F G (rad(J))
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G (rad(J))
  let Q := RationalQuotient F G (rad(J))
  let : IsClosed (V : Set A) := isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
  let : CompactSpace Q := fam.compactSpace_radicalRationalQuotient J
  let mQ := normalizedRationalQuotientHaarMeasure F G (rad(J))
  let : IsProbabilityMeasure mQ :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G (rad(J))
  obtain ⟨E, hE, hRep⟩ := ArthurTruncation.exists_compact_radical_representatives (F := F) (rad(J))
  have hle : V ≤ standardUnipotentImage F G fam.T fam.i fam.ν := by
    rw [AdelicSiegelFactors.standardUnipotentImage_eq]
    change (rad(J)).carrier _ ≤ (standardUnipotent fam.i fam.ν ∅).carrier _
    rw [fam.range_radical_eq_standardUnipotent J]
    exact (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
      fam.generic).1 ∅ J.val (Set.empty_subset _) J.property).2 (Set.empty_subset _)).2 _
  let e := rangeEquiv F i₀ (isClosedEmbedding_map_of_isClosedSubgroup F i₀ h₀).isEmbedding
  let b (u : V) : AdelicGroupPoints F U₀ := e.symm (Subgroup.inclusion hle u)
  have hb : Continuous b := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he (u : V) : map F U₀ G i₀ (b u) = u.val := by
    exact map_rangeEquiv_symm F i₀ _ (Subgroup.inclusion hle u)
  obtain ⟨E', hE', hConj⟩ := exists_isCompact_conj_unipotent fam.connectedReductive hsetup rho hρ
    (b '' E) (hE.image hb) t
  obtain ⟨m, C, hC, hBound⟩ := hf t (E' * Ω) (hE'.mul hΩ)
  refine ⟨m, C, hC, fun a ha w hw => ?_⟩
  let x := aG a * w
  let integrand : Q → ℂ := fun q => f ((Quotient.out q : V).val * x)
  let l : Q → ℂ := LeftCosetSpace.lift Γ (fun u : V => f (u.val * x)) (fun r u => by
    obtain ⟨r₀, hr₀⟩ := (mem_rationalSubgroup_range_iff (fam.iU J ≫ fam.p J) r.val).mp r.property
    change map F (fam.U J) G (fam.iU J ≫ fam.p J) (rational F (fam.U J) r₀) = r.val.val at hr₀
    change f ((r.val.val * u.val) * x) = f (u.val * x)
    rw [mul_assoc, ← hr₀]
    exact hInv _ ⟨r₀, rfl⟩ _)
  change ‖∫ q, integrand q ∂mQ‖ ≤ _
  refine (norm_integral_le_of_norm_le_const
    (C := C * Real.sqrt (δ a) * (1 + Real.log (H (aG a))) ^ m)
    (Eventually.of_forall fun q => ?_)).trans_eq (by simp)
  obtain ⟨u, hu, hq⟩ := hRep q
  have hiq : integrand q = f (u.val * x) := by
    change l (LeftCosetSpace.mk Γ (Quotient.out q)) = l (LeftCosetSpace.mk Γ u)
    exact congrArg l ((Quotient.out_eq q).trans hq.symm)
  have hm : (aG a)⁻¹ * u.val * aG a ∈ E' := by
    have h := hConj (b u) ⟨u, hu, rfl⟩ a ha
    rwa [he u] at h
  rw [hiq]
  have hx : u.val * x = aG a * (((aG a)⁻¹ * u.val * aG a) * w) := by
    dsimp only [x]
    group
  rw [hx]
  exact hBound a ha _ (Set.mul_mem_mul hm hw)

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))

local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "σ" => (fun a : Torus => 1 + Real.log (adelicHeight F G rho (aG a)))
local notation "rootLog" => (fun (a : Torus) (β : characterLattice fam.T) =>
  characterLog F T₀.toGrp (Subtype.val a) (j ≫ β))

private theorem relativeCharacterDecay_eq_exp_log' (α : characterLattice fam.T) (a : Torus) :
    relativeCharacterDecay j α a =
      Real.exp (-(1 / (Module.finrank ℚ F : ℝ)) * rootLog a α) := by
  have hp : 0 < ((normCharacter F T₀ (j ≫ α) a : ℝ≥0) : ℝ) := by
    exact_mod_cast (normCharacter F T₀ (j ≫ α) a).ne_zero.bot_lt
  have hLog : rootLog a α = Real.log ((normCharacter F T₀ (j ≫ α) a : ℝ≥0) : ℝ) := by
    exact characterLog_eq_log_characterValue F T₀ (j ≫ α) a.val
  rw [relativeCharacterDecay, Real.rpow_def_of_pos hp, hLog]
  congr 1
  ring

/-- At a simple root `α ∈ J`, a split-component equivariant automorphic function on the
parabolic quotient of `P_J` decays exponentially in the logarithm of `α`, relative to the square
root of the Siegel modulus, when its weak constant term along `P_{J ∖ α}` vanishes, it has Siegel
chamber growth, and its remainder from the constant term along `P_{J ∖ α}` has the weighted
one-root bound. -/
theorem exists_siegelRootDecay_of_weakTermVanishing
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) (J : Idx) (α : J.val) {φ : A → ℂ}
    (hAut : fam.IsAutomorphicOn hsmooth Kinf rho J φ)
    (hEq : AdelicGroupPoints.IsSplitComponentEquivariant (fam.p J) (fam.l J) φ)
    (hS : fam.IsWeakConstantTerm hsmooth Kinf rho (fam.removeSimpleRoot J α.val) φ 0)
    (hG : fam.HasSiegelChamberGrowth j rho φ)
    (hR : fam.HasWeightedSiegelChamberGrowth j rho
      (fun a => Real.sqrt (δ a) * relativeCharacterDecay j α.val a)
      (φ - fam.constantTerm (fam.removeSimpleRoot J α.val) φ))
    (t : ℝ≥0ˣ) (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Torus), a ∈ chamber t → 0 ≤ rootLog a α.val → ∀ x ∈ Ω,
        ∀ L : ℝ, 0 ≤ L → (∀ β ∈ Δ, rootLog a β ≤ L) →
        ‖φ (aG a * x)‖ ≤ C * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) := by
  let Q := fam.removeSimpleRoot J α.val
  let root : Δ := ⟨α.val, J.property α.property⟩
  have hInvW : fam.IsRadicalInvariant J φ :=
    (fam.mem_radicalIntegrableSubmodule_of_automorphicOn hsmooth Kinf rho le_rfl le_rfl hAut).1
  have hEig : ∀ b : fam.positiveSplitComponent J, fam.splitComponentRepresentation J b φ =
      parameterPower F (fam.P J) (0 + halfModulusParameter F (fam.P J)) b.val • φ := by
    intro b
    obtain ⟨b', hb', hbeq⟩ := b.property
    have hm : map F (fam.A J).toGrp (fam.M J) (fam.a J) b' ∈
        RestrictionSplitCentre.canonicalSubgroup F (fam.M J) := by
      rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
        (fam.isCompatible J).splitComponent]
      exact ⟨b', hb', rfl⟩
    have hbl : map F (fam.M J) (fam.P J) (fam.l J)
        (map F (fam.A J).toGrp (fam.M J) (fam.a J) b') = b.val := by
      rw [← map_comp_apply_of_hom]
      exact hbeq
    funext g
    rw [zero_add]
    change φ (map F (fam.P J) G (fam.p J) b.val * g) =
      parameterPower F (fam.P J) (halfModulusParameter F (fam.P J)) b.val * φ g
    rw [← hbl]
    exact hEq _ hm g
  obtain ⟨s, c, hQDec, hQZero⟩ := hS
  have hφbot := fam.isLeftInvariantUnder_rationalImage_of_le
    (show fam.bot ≤ J from Set.empty_subset _) hAut.1
  have hQGrow : fam.HasSiegelChamberGrowth j rho (fam.constantTerm Q φ) :=
    fam.hasSiegelChamberGrowth_constantTerm_of_radicalInvariant j rho hsetup hrho Q hG
      (fun q hq g => hφbot q (fam.radical_rationalImage_le_minimalParabolic Q hq) g)
  obtain ⟨r, hOff, hPos, hr, hSplit⟩ := fam.exists_siegelFundamentalRays j hsetup
  have hαQ : α.val ∉ Q.val := fun h => h.2.2 rfl
  obtain ⟨b, hb⟩ := hSplit Q root hαQ
  have hStrict := fam.norm_parameterPower_lt_one_on_relativeSiegelRay
    standardNestedHalfModulusCompatibility j hsetup rho hN hsmooth Kinf J α (r root) (hr root)
    (hPos root).ne' b hb (lam := 0) (map_zero _) hInvW hEig hQGrow hQDec hQZero.symm
  obtain ⟨ε₁, hε₁, m₁, C₁, hC₁, hRay⟩ := fam.exists_siegelChamberRayDecay_of_exponentDecomposition
    j rho standardNestedHalfModulusCompatibility hsetup hN Q hQDec hQGrow root (r root) (hr root)
    (hPos root) (fun β hβ hn => hOff root ⟨β, hβ⟩ (fun he => hn (congrArg Subtype.val he))) b hb
    hStrict t Ω hΩ
  obtain ⟨m₂, C₂, hC₂, hRest⟩ := hR t Ω hΩ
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
  have hA₀ : 0 ≤ σ a := by
    dsimp only
    linarith [Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a))]
  have h₁ : ‖fam.constantTerm Q φ (aG a * x)‖ ≤
      C₁ * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) :=
    (hRay a ha x hx L hL hUpper).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (le_max_left _ _))
        (mul_nonneg hC₁ (Real.sqrt_nonneg _))) hExp₁
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg hC₁ (Real.sqrt_nonneg _))
        (pow_nonneg (le_trans zero_le_one hL₁) _)))
  have h₂ : ‖(φ - fam.constantTerm Q φ) (aG a * x)‖ ≤
      (C₂ * V ^ m₂) * Real.sqrt (δ a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val) := by
    have hBound := hRest a ha x hx
    change ‖(φ - fam.constantTerm Q φ) (aG a * x)‖ ≤
      C₂ * (Real.sqrt (δ a) * relativeCharacterDecay j α.val a) * (σ a) ^ m₂ at hBound
    rw [fam.relativeCharacterDecay_eq_exp_log' j α.val a] at hBound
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
        (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hV _))
          (Real.sqrt_nonneg _)) (pow_nonneg (le_trans zero_le_one hL₁) _))
  have hSum : φ = fam.constantTerm Q φ + (φ - fam.constantTerm Q φ) := by abel
  conv_lhs => rw [hSum]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
    (by dsimp only [C]; rw [add_mul, add_mul, add_mul])

private theorem poly_mul_exp_neg_le' (B ε x : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hx : 0 ≤ x)
    (p : ℕ) :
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
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (pow_nonneg hε.le _))
        (Real.exp_pos _).le
    _ = _ := by rw [← he]; ring

/-- **Ambient chamber decay from weak-term vanishing.** A split-component equivariant automorphic
function on the parabolic quotient of `P_J` whose weak constant terms along `P_{J ∖ α}` vanish
for every `α ∈ J`, which has Siegel chamber growth, and whose remainders from the constant terms
along `P_{J ∖ α}` have the weighted one-root bounds, satisfies `HasSiegelLogDecayAlongLevi`. -/
theorem hasSiegelLogDecayAlongLevi_of_weakTermVanishing
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) (J : Idx) {φ : A → ℂ}
    (hAut : fam.IsAutomorphicOn hsmooth Kinf rho J φ)
    (hEq : AdelicGroupPoints.IsSplitComponentEquivariant (fam.p J) (fam.l J) φ)
    (hS : ∀ α ∈ J.val, fam.IsWeakConstantTerm hsmooth Kinf rho (fam.removeSimpleRoot J α) φ 0)
    (hG : fam.HasSiegelChamberGrowth j rho φ)
    (hR : ∀ α : J.val, fam.HasWeightedSiegelChamberGrowth j rho
      (fun a => Real.sqrt (δ a) * relativeCharacterDecay j α.val a)
      (φ - fam.constantTerm (fam.removeSimpleRoot J α.val) φ)) :
    fam.HasSiegelLogDecayAlongLevi j rho J φ := by
  classical
  intro t Ω hΩ B hB p
  have hFin := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  let : Fintype J.val := (hFin.subset J.property).fintype
  choose ε hε m C hC hRay using fun α : J.val =>
    fam.exists_siegelRootDecay_of_weakTermVanishing j rho hsmooth Kinf hsetup hN hrho J α hAut hEq
      (hS α.val α.property) hG (hR α) t Ω hΩ
  obtain ⟨V, hV, hVbound⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hsetup hN t
  obtain ⟨m₀, C₀, hC₀, hBase⟩ := hG t Ω hΩ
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
  have hσ₀ : 0 ≤ σ a := by
    dsimp only
    linarith [Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a))]
  have hBound := hVbound a ha (B + v r) (add_nonneg hB hr) hUpper
  cases r with
  | none =>
    have hH : σ a ≤ V * (1 + B) := by simpa only [v, Option.elim_none, add_zero] using hBound
    calc
      _ ≤ C₀ * Real.sqrt (δ a) * (σ a) ^ m₀ * (σ a) ^ p :=
        mul_le_mul_of_nonneg_right (hBase a ha x hx) (pow_nonneg hσ₀ _)
      _ = C₀ * Real.sqrt (δ a) * (σ a) ^ (m₀ + p) := by rw [pow_add, mul_assoc]
      _ ≤ C₀ * Real.sqrt (δ a) * (V * (1 + B)) ^ (m₀ + p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₀ hH _)
          (mul_nonneg hC₀ (Real.sqrt_nonneg _))
      _ = base * Real.sqrt (δ a) := by dsimp only [base]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun α _ => hTail₀ α))) (Real.sqrt_nonneg _)
  | some α =>
    let s := rootLog a α.val
    have hs : 0 ≤ s := hr
    have hL : 0 ≤ B + s := add_nonneg hB hs
    have hPoly := poly_mul_exp_neg_le' B (ε α) s hB (hε α) hs (m α + p)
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

/-- **Ambient chamber decay from weak-term vanishing, growth and remainders.** For a compatible
standard parabolic family of `G` over a number field, an algebraic Siegel setup
`(fam.T, fam.i, fam.ν, T₀, j)` of `G`, a closed matrix embedding `rho` of positive size, a
standard index `J` and an automorphic function `φ` on the parabolic quotient of `P_J` (for
`hsmooth`, `Kinf`, `rho`) that is split-component equivariant, assume:

- for every `α ∈ J` the weak constant term of `φ` along `P_{J ∖ α}` is `0`;
- `φ` has Siegel chamber growth;
- for every `α ∈ J`, `φ - C_{J ∖ α} φ` has weighted Siegel chamber growth for the weight
  `δ(a)^{1/2} · relativeCharacterDecay j α a`.

Then `fam.HasSiegelLogDecayAlongLevi j rho J φ`. -/
def AmbientDecayOfWeakTermVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T₀ ⟶ fam.T), IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (J : StandardIndex F G fam.i fam.ν)
      (φ : AdelicGroupPoints F G → ℂ),
      fam.IsAutomorphicOn hsmooth Kinf rho J φ →
      IsSplitComponentEquivariant (fam.p J) (fam.l J) φ →
      (∀ α ∈ J.val, fam.IsWeakConstantTerm hsmooth Kinf rho (fam.removeSimpleRoot J α) φ 0) →
      fam.HasSiegelChamberGrowth j rho φ →
      (∀ α : J.val, fam.HasWeightedSiegelChamberGrowth j rho
        (fun a => Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) *
          relativeCharacterDecay j α.val a)
        (φ - fam.constantTerm (fam.removeSimpleRoot J α.val) φ)) →
      fam.HasSiegelLogDecayAlongLevi j rho J φ

theorem ambientDecayOfWeakTermVanishing : AmbientDecayOfWeakTermVanishingStatement := by
  intro F _ _ G _ _ _ fam T₀ j hsetup N d rho hN hrho hsmooth Kinf J φ hAut hEq hS hG hR
  exact fam.hasSiegelLogDecayAlongLevi_of_weakTermVanishing j rho hsmooth Kinf hsetup hN hrho J
    hAut hEq hS hG hR

end Langlands.Global
