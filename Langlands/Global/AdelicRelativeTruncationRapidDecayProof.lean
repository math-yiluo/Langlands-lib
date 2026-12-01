import Langlands.Global.AdelicRelativeTruncationRapidDecayStatement
import Langlands.Global.AdelicRelativeSiegelDecomposition
import Langlands.Global.AdelicIwasawaChamberBounds
import Langlands.Global.AdelicHeightMinimumLeviRestriction
import Langlands.Global.ArthurCuspidalRepresentativeBounds
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Relatively truncated automorphic forms are rapidly decreasing on Siegel sets -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical Pointwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  ArthurTruncation ArthurParabolicSpaces PositiveRealTorus RepresentationGrowth
  Automorphic.GroupSchemeFunctions

section Exponential

variable {F : Type} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffine H.X.left]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ H} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

omit [NumberField F] in
private theorem parameterRealPart_realToComplex (P : GroupScheme (Spec (CommRingCat.of F)))
    (lam : RealCharacterParameter F P) :
    parameterRealPart F P (realToComplexParameter P lam) = lam := by
  induction lam using TensorProduct.inductionOn with
  | tmul t χ => simp [realToComplexParameter_tmul, parameterRealPart_tmul]
  | add x y hx hy => simp [hx, hy]

omit [Mono i.hom.hom.left] in
/-- The exponential of a finite sum of root evaluations of the minimal height is bounded by a
power of the adelic matrix height. -/
theorem exists_exp_sum_eval_height_le (hi : IsMaximalSplitTorus i)
    {K : Subgroup (AdelicGroupPoints F H)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {N : ℕ}
    (rho : MatrixRepresentation H (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (S : Finset (characterLattice T)) :
    ∃ A d : ℝ, 0 < A ∧ 0 ≤ d ∧ ∀ g : AdelicGroupPoints F H,
      Real.exp (∑ β ∈ S, eval T β (height hi hK hρ g)) ≤ A * adelicHeight F H rho g ^ d := by
  choose m hm using fun β : characterLattice T => hρ.surjective ((1 : ℝ) ⊗ₜ[ℤ] β)
  let lam : RealCharacterParameter F (Standard.parabolicScheme i ν ∅) := ∑ β ∈ S, m β
  obtain ⟨A, d, hA, hd, hb⟩ :=
    hK.exists_norm_heightPower_le_adelicHeight rho hN hrho (realToComplexParameter _ lam)
  refine ⟨A, d, hA, hd, fun g => ?_⟩
  have hsum : ∑ β ∈ S, eval T β (height hi hK hρ g) =
      realParameterPairing F _ lam (hK.height g) := by
    simp only [lam, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [eval_eq_pair, ← hm β, ArthurTruncation.height, pair_toA0]
  have h := hb g
  rw [hK.norm_heightPower, parameterRealPart_realToComplex] at h
  rw [hsum]
  exact h

end Exponential

/-- Converting a polynomial bound for `e^s` in a height `H ≥ 1` into the decay of a negative
power of `H / κ`. -/
private theorem div_rpow_neg_le_exp {A d κ H s : ℝ} (n : ℕ) (hA : 0 < A) (hκ : 0 < κ)
    (hH : 1 ≤ H) (hs : Real.exp s ≤ A * H ^ d) :
    (H / κ) ^ (-((⌈(n : ℝ) * d⌉₊ : ℕ) : ℝ)) ≤
      κ ^ ((⌈(n : ℝ) * d⌉₊ : ℕ) : ℝ) * A ^ n * Real.exp (-(n : ℝ) * s) := by
  set m : ℕ := ⌈(n : ℝ) * d⌉₊
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h1 : (H / κ) ^ (-(m : ℝ)) = κ ^ (m : ℝ) * (H ^ (m : ℝ))⁻¹ := by
    rw [Real.rpow_neg (div_pos hH0 hκ).le, Real.div_rpow hH0.le hκ.le, inv_div, div_eq_mul_inv]
  have h2 : Real.exp ((n : ℝ) * s) ≤ A ^ n * H ^ (m : ℝ) := by
    calc
      Real.exp ((n : ℝ) * s) = Real.exp s ^ n := Real.exp_nat_mul s n
      _ ≤ (A * H ^ d) ^ n := pow_le_pow_left₀ (Real.exp_pos s).le hs n
      _ = A ^ n * H ^ ((n : ℝ) * d) := by
        rw [mul_pow, ← Real.rpow_natCast (H ^ d) n, ← Real.rpow_mul hH0.le, mul_comm d]
      _ ≤ A ^ n * H ^ (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (Nat.le_ceil _))
          (pow_nonneg hA.le n)
  have hHm : 0 < H ^ (m : ℝ) := Real.rpow_pos_of_pos hH0 _
  have he : 0 < Real.exp ((n : ℝ) * s) := Real.exp_pos _
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hκ.le _)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he, inv_mul_le_iff₀ hHm,
    mul_comm (H ^ (m : ℝ))]
  exact h2

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "zM" => positivePointMap F M (fam.A J) (fam.a J)

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono
omit [NumberField F] in
local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J

/-- The height of a positive central point `z` of `M_J` is bounded by a power of the height of
`x`, whenever `z n₁ = g x k⁻¹` with `n₁` of norm one, `g` in a fixed compact set and `k` in a
fixed compact subgroup. -/
theorem exists_centralPositive_heightAtLeastOne_le {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hrho : IsClosedSubgroup rho) {Ω : Set AG} (hΩ : IsCompact Ω)
    {K : Subgroup AG} (hK : IsCompact (K : Set AG)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ (w : intrinsicSubgroup F (fam.A J)) (n₁ : normOneSubgroup F M)
      (g x : AG) (k : K), g ∈ Ω → jA (zM w * n₁) = g * x * k.val⁻¹ →
        adelicHeightAtLeastOne rho (jA (zM w)) ≤ C * adelicSourceNorm F G rho x ^ d := by
  have hM : IsConnectedReductive M := hL
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  have hcl : IsClosedSubgroup (rho.restrict j) := (fam.isClosedSubgroup_levi J).comp hrho
  let : (characterRestrict (fam.a J)).range.FiniteIndex :=
    characterRestrictionFiniteIndexStatement F M hM (fam.A J) (fam.a J) hs
  obtain ⟨I, _, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨C₁, hC₁, d, hb⟩ :=
    exists_adelicHeight_positivePointMap_le F (rho.restrict j) hN hcl (fam.A J) (fam.a J) e
  obtain ⟨BΩ, hBΩ⟩ := (hΩ.image (continuous_adelicHeight F G rho hN)).bddAbove
  obtain ⟨BK, hBK⟩ := (hK.image (continuous_adelicHeight F G rho hN)).bddAbove
  let κ : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hκ : 0 ≤ κ := pow_nonneg (Nat.cast_nonneg N) _
  have hΩ1 : 0 ≤ max BΩ 1 := zero_le_one.trans (le_max_right _ _)
  have hK1 : 0 ≤ max BK 1 := zero_le_one.trans (le_max_right _ _)
  let c : ℝ := max BΩ 1 * max BK 1 * κ
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hΩ1 hK1) hκ
  refine ⟨C₁ * c ^ d, mul_nonneg hC₁ (pow_nonneg hc d), d, fun w n₁ g x k hg hx => ?_⟩
  have hres (m : AM) : adelicHeight F M (rho.restrict j) m = adelicHeight F G rho (jA m) := by
    simp only [adelicHeight, adelicMatrix_restrict]
  have hgx : adelicHeight F G rho (g * x * k.val⁻¹) ≤ c * adelicSourceNorm F G rho x := by
    have hgB : adelicHeight F G rho g ≤ max BΩ 1 :=
      (hBΩ ⟨g, hg, rfl⟩).trans (le_max_left _ _)
    have hkB : adelicHeight F G rho k.val⁻¹ ≤ max BK 1 := by
      rw [adelicHeight_inv]
      exact (hBK ⟨k.val, k.property, rfl⟩).trans (le_max_left _ _)
    have hx1 := one_le_adelicHeight F G rho hN x
    have hg1 := one_le_adelicHeight F G rho hN g
    calc
      adelicHeight F G rho (g * x * k.val⁻¹) ≤
          adelicHeight F G rho (g * x) * adelicHeight F G rho k.val⁻¹ :=
        adelicHeight_mul_le F G rho hN _ _
      _ ≤ (adelicHeight F G rho g * adelicHeight F G rho x) * max BK 1 :=
        mul_le_mul (adelicHeight_mul_le F G rho hN g x) hkB
          (zero_le_one.trans (one_le_adelicHeight F G rho hN _))
          (mul_nonneg (zero_le_one.trans hg1) (zero_le_one.trans hx1))
      _ ≤ (max BΩ 1 * adelicHeight F G rho x) * max BK 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgB (zero_le_one.trans hx1)) hK1
      _ = c * adelicSourceNorm F G rho x := by
        rw [adelicHeight_eq_scalar_mul_sourceNorm]
        ring
  have h0 : 0 ≤ adelicHeight F G rho (g * x * k.val⁻¹) :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN _)
  rw [adelicHeightAtLeastOne_eq hN, ← hres]
  calc
    adelicHeight F M (rho.restrict j) (zM w) ≤
        C₁ * adelicHeight F M (rho.restrict j) (zM w * n₁) ^ d := hb w n₁
    _ = C₁ * adelicHeight F G rho (g * x * k.val⁻¹) ^ d := by rw [hres, hx]
    _ ≤ C₁ * (c * adelicSourceNorm F G rho x) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hgx d) hC₁
    _ = C₁ * c ^ d * adelicSourceNorm F G rho x ^ d := by ring

/-- **The estimate for one standard parabolic.** For the standard parabolic `P_J`, there is a
threshold such that, for `T` beyond it, the relative truncation `Λ^{T,P_J} φ` of an automorphic
form `φ` on `U_J(𝔸) M_J(F) \ G(𝔸)` is bounded on every Siegel set by a fixed power of the
height times `e^{−n Σ_{β ∈ J} β(H_0(x))}`, for every `n`. -/
theorem exists_relativeTruncation_bound (D : RelativeRootReflectionData fam.i)
    {K : Subgroup AG} (hmax : IsMaximalCompactSubgroup F G K)
    (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    (hKP : IsIwasawaCompact (fam.p J) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ SR : Finset (characterLattice fam.T), (SR : Set (characterLattice fam.T)) = J.val →
      ∀ φ : AG → ℂ, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ →
      ∀ Tp : V fam.T, (∀ β ∈ J.val, c < eval fam.T β Tp) →
      ∀ C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
          (Standard.leviScheme fam.i fam.ν ∅),
        C.compactSubgroup = K →
      ∀ T₁ : V fam.T, ∃ r : ℝ, ∀ n : ℕ, ∃ B : ℝ,
        ∀ x ∈ siegelSet fam.maximalSplit hK hρ C SR T₁,
          ‖relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ x‖ ≤
            B * adelicSourceNorm F G rho x ^ r *
              Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ x)) := by
  obtain ⟨DL, -⟩ := relativeRootReflectionExistence F M hL fam.T tL hiL
  have hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅) :=
    bijective_restrictToTorus_minimal F M fam.T tL fam.ν hL hiL hνL
  have hKR := fam.projectedLevi_isIwasawaCompact J hK
  have hcl : IsClosedSubgroup (rho.restrict j) := (fam.isClosedSubgroup_levi J).comp hrho
  have hroots : simpleRelativeRoots tL fam.ν = J.val := (fam.intrinsicStandardRootData J).2.2.1
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  have hcen : IsCentral (fam.a J) := hs.isCentralSplitTorus.isCentral
  obtain ⟨f, hf, -⟩ := fam.exists_splitComponent_torusFactor J
  have hcf : IsCentral (CommGroupScheme.groupHom f ≫ tL) := hf ▸ hcen
  obtain ⟨c, hc⟩ := fam.exists_threshold_centralSlice_bound J hmax hK hKP DL hρL rho hsmooth hN hrho
  refine ⟨c, fun SR hSR φ hφ Tp hTp C hC T₁ => ?_⟩
  obtain ⟨CM, hCM, Ω, hΩ, hdec⟩ := fam.exists_relativeSiegel_decomposition J hK hρ hρL C hC
  obtain ⟨r₀, hr₀, hslice⟩ := hc Tp (by rw [hroots]; exact hTp) φ hφ CM hCM T₁
    (fun w : intrinsicSubgroup F (fam.A J) => zM w)
    (fam.map_positivePointMap_mem_positiveCentralTorusPoints J)
  obtain ⟨C₂, hC₂, d₁, hcent⟩ :=
    fam.exists_centralPositive_heightAtLeastOne_le J rho hN hrho hΩ hK.isCompact
  obtain ⟨A, d₂, hA, hd₂, hexp⟩ :=
    exists_exp_sum_eval_height_le hiL hKR hρL (rho.restrict j) hN hcl SR
  let κ : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hκ : 0 < κ := pow_pos (Nat.cast_pos.mpr hN) _
  refine ⟨(d₁ : ℝ) * r₀, fun n => ?_⟩
  obtain ⟨B, hB⟩ := hslice ⌈(n : ℝ) * d₂⌉₊
  refine ⟨|B| * C₂ ^ r₀ * κ ^ ((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ) * A ^ n, fun x hx => ?_⟩
  obtain ⟨u, w, y, k, g, n₁, hg, hxeq, hyS, hy1, hgx, hβ⟩ := hdec SR hSR T₁ x hx
  have hcφ : Continuous φ := hφ.2.1.1
  have hφL : ∀ a ∈ parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J),
      ∀ x, φ (a * x) = φ x := hφ.1
  -- the relative truncation at `x` is a Levi truncation of a central translate
  have htr : relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ x =
      truncation hL hiL DL hKR hρL Tp (fun v => φ (jA (zM w) * jA v * k.val)) y := by
    rw [hxeq, mul_assoc, fam.relativeTruncation_outerRadical_mul J D hK hρ hSR Tp hcφ hφL u,
      fam.relativeTruncation_eq_truncation_leviSlice J D hK hρ hSR Tp hcφ hφL DL hρL (zM w * y) k]
    have key := truncation_rightTranslate_splitCentral hiL hKR hρL hL DL f hs.1.1.1 hcf w.val Tp
      (fun v => φ (jA v * k.val)) y
    have hz : map F (fam.A J).toGrp M (CommGroupScheme.groupHom f ≫ tL) w.val = zM w := by
      rw [hf]
      rfl
    dsimp only at key
    rw [hz] at key
    rw [(positivePointMap_commute F M (fam.A J) (fam.a J) hcen w y).eq, ← key]
    congr 1
    funext v
    rw [← (positivePointMap_commute F M (fam.A J) (fam.a J) hcen w v).eq, map_mul]
  rw [htr]
  -- the three estimates
  have h1 := hB w k y hyS hy1
  have h2 := hcent w n₁ g x k hg hgx
  have hxpos : 0 < adelicSourceNorm F G rho x := adelicSourceNorm_pos F G rho hN x
  have hsum : ∑ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ x) =
      ∑ β ∈ SR, eval fam.T β (height hiL hKR hρL y) := Finset.sum_congr rfl hβ
  have hyN : adelicSourceNorm F M (rho.restrict j) y = adelicHeight F M (rho.restrict j) y / κ := by
    rw [adelicHeight_eq_scalar_mul_sourceNorm]
    exact (mul_div_cancel_left₀ _ hκ.ne').symm
  have h4 : adelicSourceNorm F M (rho.restrict j) y ^ (-((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ)) ≤
      κ ^ ((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ) * A ^ n *
        Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ x)) := by
    rw [hsum, hyN]
    exact div_rpow_neg_le_exp n hA hκ (one_le_adelicHeight F M (rho.restrict j) hN y) (hexp y)
  have h5 : adelicHeightAtLeastOne rho (jA (zM w)) ^ r₀ ≤
      C₂ ^ r₀ * adelicSourceNorm F G rho x ^ ((d₁ : ℝ) * r₀) := by
    calc
      adelicHeightAtLeastOne rho (jA (zM w)) ^ r₀ ≤ (C₂ * adelicSourceNorm F G rho x ^ d₁) ^ r₀ :=
        Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) h2 hr₀
      _ = C₂ ^ r₀ * adelicSourceNorm F G rho x ^ ((d₁ : ℝ) * r₀) := by
        rw [Real.mul_rpow hC₂ (pow_nonneg hxpos.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hxpos.le]
  have hH1 : 0 ≤ adelicHeightAtLeastOne rho (jA (zM w)) ^ r₀ :=
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hS : 0 ≤ adelicSourceNorm F M (rho.restrict j) y ^ (-((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ)) :=
    Real.rpow_nonneg (adelicSourceNorm_pos F M (rho.restrict j) hN y).le _
  calc
    _ ≤ B * adelicHeightAtLeastOne rho (jA (zM w)) ^ r₀ *
          adelicSourceNorm F M (rho.restrict j) y ^ (-((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ)) := h1
    _ ≤ |B| * adelicHeightAtLeastOne rho (jA (zM w)) ^ r₀ *
          adelicSourceNorm F M (rho.restrict j) y ^ (-((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hH1) hS
    _ ≤ |B| * (C₂ ^ r₀ * adelicSourceNorm F G rho x ^ ((d₁ : ℝ) * r₀)) *
          (κ ^ ((⌈(n : ℝ) * d₂⌉₊ : ℕ) : ℝ) * A ^ n *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ x))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h5 (abs_nonneg B)) h4 hS
        (mul_nonneg (abs_nonneg B) (mul_nonneg (Real.rpow_nonneg hC₂ _)
          (Real.rpow_nonneg hxpos.le _)))
    _ = _ := by ring

end StandardParabolicFamily

/-- **Arthur 2005, Proposition 13.2(a) for the Levi subgroup `M_R`.** Relatively truncated
automorphic forms are rapidly decreasing on Siegel sets. -/
theorem relativeTruncationRapidDecay : RelativeTruncationRapidDecayStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕 D hρ K hmax hK₀ hKS _ N d rho hsmooth hrho Kinf
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : Subsingleton (AdelicGroupPoints F G) := by
      let : IsClosedImmersion rho.hom.hom.left := hrho
      let : Mono rho.hom.hom := Over.mono_of_mono_left _
      exact ⟨fun x y => rho.pointMatrix_injective _ (Subsingleton.elim _ _)⟩
    refine ⟨0, fun SR _ φ _ Tp _ C _ T₁ => ⟨0, fun n =>
      ⟨‖relativeTruncation hG hi D hK₀ hρ SR Tp φ 1‖ *
        Real.exp ((n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK₀ hρ 1)), fun x _ => ?_⟩⟩⟩
    rw [hsub.elim x 1, Real.rpow_zero, mul_one, mul_assoc, ← Real.exp_add,
      show ∀ a b : ℝ, a * b + -a * b = 0 from fun a b => by ring, Real.exp_zero, mul_one]
  · have key : ∀ SR : Finset (characterLattice T), ∃ c : ℝ, SR ⊆ simpleFinset ν hG hi →
        ∀ φ : AdelicGroupPoints F G → ℂ,
          𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SR) φ →
        ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
        ∀ C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅),
          C.compactSubgroup = K →
        ∀ T₁ : V T, ∃ r : ℝ, ∀ n : ℕ, ∃ B : ℝ, ∀ x ∈ siegelSet hi hK₀ hρ C SR T₁,
          ‖relativeTruncation hG hi D hK₀ hρ SR Tp φ x‖ ≤
            B * adelicSourceNorm F G rho x ^ r *
              Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK₀ hρ x)) := by
      intro SR
      by_cases hSR : SR ⊆ simpleFinset ν hG hi
      · let J : StandardIndex F G 𝓕.i 𝓕.ν := 𝓕.finsetIndex SR
        have hJ : (SR : Set (characterLattice T)) = J.val := by
          change (SR : Set (characterLattice T)) = ↑SR ∩ simpleRelativeRoots i ν
          exact (Set.inter_eq_left.mpr fun α hα =>
            (mem_simpleFinset hG hi).mp (hSR hα)).symm
        have hKP : IsIwasawaCompact (𝓕.p J) K := by
          change IsIwasawaCompact (Standard.parabolicHom i ν J.val) K
          rw [← hJ]
          exact hKS ⟨SR, Finset.mem_powerset.mpr hSR⟩
        obtain ⟨c, hc⟩ :=
          𝓕.exists_relativeTruncation_bound J D hmax hK₀ hρ hKP rho hsmooth hN hrho
        exact ⟨c, fun _ φ hφ Tp hTp C hC T₁ =>
          hc SR hJ φ hφ Tp (fun β hβ => hTp β (J.property hβ)) C hC T₁⟩
      · exact ⟨0, fun h => absurd h hSR⟩
    choose c hc using key
    refine ⟨∑ S ∈ (simpleFinset ν hG hi).powerset, |c S|,
      fun SR hSR φ hφ Tp hTp C hC T₁ => ?_⟩
    have hle : c SR ≤ ∑ S ∈ (simpleFinset ν hG hi).powerset, |c S| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun S => |c S|)
        (fun _ _ => abs_nonneg _) (Finset.mem_powerset.mpr hSR))
    exact hc SR hSR φ hφ Tp (fun α hα => hle.trans_lt (hTp α hα)) C hC T₁

end Langlands.Global
