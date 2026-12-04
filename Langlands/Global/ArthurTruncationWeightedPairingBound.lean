import Langlands.Global.ArthurTruncationLinearL2Bound

/-! # A pointwise bound for a single-truncation pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped Classical CategoryTheory.MonObj ContDiff ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Automorphic.GroupSchemeFunctions RepresentationGrowth AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi
local notation "H" => adelicSourceNorm F G rho

/-- For a generic cocharacter `ν` (fixing the positive chamber), beyond a fixed threshold, a
finite family of derivative bounds controls one truncated function times a function of
polynomial growth, pointwise on the whole norm-one quotient. The decay power can be chosen to
match the growth power of the second factor. -/
def NormOneTruncationWeightedPairingBoundStatement : Prop :=
    IsGenericCocharacter i ν → 0 < N → IsClosedSubgroup rho →
    ∃ c : ℝ, ∀ U : Set (V T),
      (∀ α ∈ Δf, BddAbove ((fun Tp => |eval T α Tp|) '' U)) →
      (∀ Tp ∈ U, ∀ α ∈ Δ, c < eval T α Tp) →
      ∀ (K₀ : Subgroup (FiniteAdelicGroupPoints F G)) (hK₀c : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G))),
        IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) → ∀ (p : ℝ) (n : ℕ), 0 < n →
        ∃ (ops : Finset (NormOneDifferentialWord e)) (B : ℝ), 0 ≤ B ∧
          ∀ φ : A₁ → ℂ, IsNormOneCr atlas ∞ K₀ hK₀c φ →
          ∀ b : NormOneDifferentialWord e → ℝ, (∀ D ∈ ops, 0 ≤ b D) →
          (∀ D ∈ ops, ∀ x : A₁, ‖normOneDifferential atlas D φ x‖ ≤ b D * H x ^ p) →
          ∀ (ψ : A₁ → ℂ) (C : ℝ), 0 ≤ C → (∀ aR ∈ Γ₁, ∀ x, ψ (aR * x) = ψ x) →
          (∀ x : A₁, ‖ψ x‖ ≤ C * H x ^ (n : ℝ)) →
          ∀ Tp ∈ U, ∀ x : A₁,
            ‖normOneTruncation hG hi D hK hρ Tp φ x * starRingEnd ℂ (ψ x)‖ ≤
              C * (B * ∑ D ∈ ops, b D)

set_option maxHeartbeats 4800000 in
theorem exists_normOneTruncation_weightedPairing_le :
    NormOneTruncationWeightedPairingBoundStatement atlas hG hi D hK hρ rho := by
  intro hν hN hClosed
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨cEst, hFam⟩ := normOneFamilyEstimateOn.{0, 0} hG hi hν D hK hρ atlas rho hN hClosed
  obtain ⟨cAdj, hAdj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cEst cAdj, fun U hU hReg K₀ hK₀c hK₀o p n hn => ?_⟩
  let := atlas.chartedSpace
  obtain ⟨cH, hcH, hH⟩ := exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  obtain ⟨S, T₁, hS, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  let n₀ : ℕ := ⌈p⌉₊ + 1
  have hn₀ : p - (n₀ : ℝ) ≤ 0 := by
    have := Nat.le_ceil p
    simp only [n₀, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨r, ops, factor, _, _, hEst⟩ := hFam U hU S hS T₁ n n₀ hn (Nat.succ_pos _) K₀ hK₀c hK₀o
  let B := (factor : ℝ) * cH ^ (p - (n₀ : ℝ))
  have hB : 0 ≤ B := mul_nonneg factor.coe_nonneg (Real.rpow_nonneg hcH.le _)
  refine ⟨ops, B, hB, fun φ hφ b hb hφB ψ C hC hψ hψB Tp hTp x => ?_⟩
  have hφc : Continuous φ := continuous_of_isNormOneCr atlas hK₀o hφ
  have hTpAdj : ∀ a ∈ Δ, cAdj < eval T a Tp := fun a ha => (le_max_right _ _).trans_lt (hReg Tp hTp a ha)
  have hloc := normOneTruncation_locallyBounded hG hi D hK hρ Tp
    (fun f hf => ((hAdj Tp hTpAdj).1 f hf).1)
    hφc.measurable (fun S hS => by
      obtain ⟨M, hM⟩ := (hS.image hφc.norm).bddAbove
      exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩)
    (fun δ hδ y => hφ.1 ⟨δ, hδ⟩ y)
  let M := (∑ D ∈ ops, b D) * cH ^ (p - (n₀ : ℝ))
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg hb) (Real.rpow_nonneg hcH.le _)
  have hsup : (⨆ y : A₁, ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) *
      ∑ D ∈ ops, ENNReal.ofReal ‖normOneDifferential atlas D φ y‖) ≤ ENNReal.ofReal M := by
    refine iSup_le fun y => ?_
    have hy : 0 < H y := hcH.trans_le (hH y)
    have hterm (D : NormOneDifferentialWord e) (hD : D ∈ ops) :
        ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) * ENNReal.ofReal ‖normOneDifferential atlas D φ y‖ ≤
          ENNReal.ofReal (b D * cH ^ (p - (n₀ : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H y ^ (-(n₀ : ℝ)) * (b D * H y ^ p) :=
          mul_le_mul_of_nonneg_left (hφB D hD y) (Real.rpow_nonneg hy.le _)
        _ = b D * H y ^ (p - (n₀ : ℝ)) := by
          rw [Real.rpow_sub hy, div_eq_mul_inv, ← Real.rpow_neg hy.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hcH (hH y) hn₀) (hb D hD)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun D hD => mul_nonneg (hb D hD) (Real.rpow_nonneg hcH.le _)),
      ← Finset.sum_mul]
  have hsiegel (y : A₁) (hy : y.val ∈ siegelSet hi hK hρ S Δf T₁) :
      H y ^ (n : ℝ) * ‖normOneTruncation hG hi D hK hρ Tp φ y‖ ≤ B * ∑ D ∈ ops, b D := by
    have hcr : ∀ _ : PUnit.{1}, IsNormOneCr atlas r K₀ hK₀c φ :=
      fun _ => ⟨hφ.1, hφ.2.1, fun g => (hφ.2.2 g).of_le (by exact_mod_cast le_top)⟩
    have hT : ∀ a ∈ Δ, cEst < eval T a Tp := fun a ha => (le_max_left _ _).trans_lt (hReg Tp hTp a ha)
    obtain ⟨_, hineq⟩ := hEst Tp hTp hT PUnit.{1} (Measure.dirac PUnit.unit) (fun _ => φ)
      hcr (hφc.measurable.comp measurable_snd) y hy
    simp only [lintegral_dirac] at hineq
    have hy₀ : 0 ≤ H y := hcH.le.trans (hH y)
    have h := hineq.trans (mul_le_mul' le_rfl hsup)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀ _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul factor.coe_nonneg] at h
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg factor.coe_nonneg hM)).mp h
    convert hr using 1
    unfold B M
    ring
  have hx : x.val ∈ (parabolicRationalImage (Standard.parabolicHom i ν (Δf : Set (characterLattice T))) : Set A) *
      siegelSet hi hK hρ S Δf T₁ :=
    (hcover Δf (Finset.mem_powerset.mpr (subset_refl Δf))).symm ▸ mem_univ _
  obtain ⟨aR, hγ, y, hy, hxy⟩ := mem_mul.mp hx
  have hγΓ : aR ∈ Γ := by
    obtain ⟨γ₀, _, rfl⟩ := hγ
    exact γ₀.2
  have hγ₁ : aR ∈ A₁ := rationalSubgroup_le_normOneSubgroup F G hγΓ
  have hy₁ : y ∈ A₁ := ((A₁).mul_mem_cancel_left hγ₁).mp (hxy.symm ▸ x.property)
  let γ₁ : A₁ := ⟨aR, hγ₁⟩
  let y₁ : A₁ := ⟨y, hy₁⟩
  have hγQ : γ₁ ∈ Γ₁ := by
    obtain ⟨δ, hδ⟩ := hγΓ
    exact ⟨δ, Subtype.ext hδ⟩
  have hxy₁ : γ₁ * y₁ = x := Subtype.ext hxy
  rw [← hxy₁, hloc.2.2 γ₁ hγQ, hψ γ₁ hγQ, norm_mul, Complex.norm_conj]
  calc
    _ ≤ ‖normOneTruncation hG hi D hK hρ Tp φ y₁‖ * (C * H y₁ ^ (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hψB y₁) (norm_nonneg _)
    _ = C * (H y₁ ^ (n : ℝ) * ‖normOneTruncation hG hi D hK hρ Tp φ y₁‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsiegel y₁ hy) hC

end Langlands.Global.ArthurTruncation
