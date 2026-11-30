import Langlands.Global.ArthurNormOneFamilyEstimateOnProof
import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.ArthurTruncationSelfAdjointProof
import Langlands.Global.ArthurTruncationFiniteSum
import Langlands.Global.AdelicFiniteVolumeProof

/-! # `L²` bounds of truncations that are linear in derivative bounds

* `normOneTruncation_sub`: the truncation of the restriction to `G(𝔸)¹` of a difference of two
  continuous rational-invariant functions on `G(𝔸)` is the difference of the truncations.
* `exists_normOneTruncation_eLpNorm_le`: there is a threshold `c`, depending only on the group
  data, such that for every set `U` of truncation parameters beyond `c` with bounded simple-root
  evaluations, every compact open level `K₀` and every exponent `p`, one finite set of norm-one
  differential operators `X` and one constant `A` bound the `L²` norm of `Λ^T φ`, `T ∈ U`, on
  `G(F) \ G(𝔸)¹` by `A ∑_X B_X` for every smooth `φ` of level `K₀` with
  `‖X φ(y)‖ ≤ B_X ‖y‖^p`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions AdelicSiegelFactors RepresentationGrowth

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "H" => adelicSourceNorm F G rho

include hν in
/-- The truncation of the restriction to `G(𝔸)¹` of a difference of two continuous
rational-invariant functions on `G(𝔸)` is the difference of the two truncations. -/
theorem normOneTruncation_sub (Tp : V T) {f g : A → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfi : IsLeftInvariantUnder F G Γ f) (hgi : IsLeftInvariantUnder F G Γ g) (x : A₁) :
    normOneTruncation hG hi D hK hρ Tp (fun y => f y - g y) x =
      normOneTruncation hG hi D hK hρ Tp (fun y => f y) x -
        normOneTruncation hG hi D hK hρ Tp (fun y => g y) x := by
  have h := normOneTruncation_finsetSum hG hi hν D hK hρ Tp (Finset.univ : Finset (Fin 2))
    ![f, fun y => (-1 : ℂ) * g y]
    (fun a _ => by
      fin_cases a
      · exact hf
      · exact continuous_const.mul hg)
    (fun a _ => by
      fin_cases a
      · exact hfi
      · intro k hk y
        change (-1 : ℂ) * g (k * y) = (-1 : ℂ) * g y
        rw [hgi k hk y]) x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h₁ := normOneTruncation_restrict hG hi D hK hρ hν Tp (fun y => (-1 : ℂ) * g y) x
  have h₂ := normOneTruncation_restrict hG hi D hK hρ hν Tp g x
  have hneg : normOneTruncation hG hi D hK hρ Tp (fun y => (-1 : ℂ) * g y) x =
      -normOneTruncation hG hi D hK hρ Tp (fun y => g y) x := by
    rw [h₁, truncation_const_mul, ← h₂]
    ring
  rw [show (fun y : A₁ => f y - g y) = fun y : A₁ => f y + (-1 : ℂ) * g y from
    funext fun y => by ring, h, hneg, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
include hν in
/-- **Arthur's estimate as an `L²` bound linear in derivative bounds** (Arthur 1980, Lemma 1.4;
Arthur 2005, Proposition 13.2(b)). The threshold `c` depends only on the group data. For every
set `U` of truncation parameters beyond `c` on which the simple roots have bounded absolute
values, every compact open level `K₀` and every exponent `p`, there are a finite set `ops` of
norm-one differential operators and a constant `A ≥ 0` such that every function `φ` of class
`C^∞` and level `K₀` with `‖X φ(y)‖ ≤ B_X ‖y‖^p` for all `X ∈ ops` has square integrable
truncations `Λ^T φ`, `T ∈ U`, on `G(F) \ G(𝔸)¹`, with `L²` norm at most `A ∑_{X ∈ ops} B_X`. -/
theorem exists_normOneTruncation_eLpNorm_le (μ₁ : Measure A₁) (hμ₁ : μ₁.IsHaarMeasure)
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho) :
    let μQ := LeftCosetSpace.discreteQuotientMeasure Γ₁ (isDiscrete_rationalNormOneSubgroup F G) μ₁
    ∃ c : ℝ, ∀ U : Set (V T),
      (∀ β ∈ simpleFinset ν hG hi, BddAbove ((fun Tp => |eval T β Tp|) '' U)) →
      (∀ Tp ∈ U, ∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∀ (K₀ : Subgroup (FiniteAdelicGroupPoints F G))
        (hc : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G))),
        IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) → ∀ p : ℝ,
        ∃ (ops : Finset (NormOneDifferentialWord e)) (Acst : ℝ), 0 ≤ Acst ∧
          ∀ φ : A₁ → ℂ, IsNormOneCr atlas ∞ K₀ hc φ →
          ∀ Bw : NormOneDifferentialWord e → ℝ, (∀ X ∈ ops, 0 ≤ Bw X) →
          (∀ X ∈ ops, ∀ y, ‖normOneDifferential atlas X φ y‖ ≤ Bw X * H y ^ p) →
          ∀ Tp ∈ U,
            MemLp (fun q : Q₁ => normOneTruncation hG hi D hK hρ Tp φ q.out) 2 μQ ∧
            eLpNorm (fun q : Q₁ => normOneTruncation hG hi D hK hρ Tp φ q.out) 2 μQ ≤
              ENNReal.ofReal (Acst * ∑ X ∈ ops, Bw X) := by
  intro μQ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨cEst, hFam⟩ := normOneFamilyEstimateOn.{u, 0} hG hi hν D hK hρ atlas rho hN hClosed
  obtain ⟨cAdj, hAdj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cEst cAdj, fun U hU hReg K₀ hc ho p => ?_⟩
  let := atlas.chartedSpace
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  obtain ⟨C, T₁, hC, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  let n₀ : ℕ := ⌈p⌉₊ + 1
  have hpn₀ : p - (n₀ : ℝ) ≤ 0 := by
    have := Nat.le_ceil p
    simp only [n₀, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨r, ops, B, -, -, hEst⟩ := hFam U hU C hC T₁ 1 n₀ one_pos (Nat.succ_pos _) K₀ hc ho
  let : LocallyCompactSpace A₁ := (isClosed_normOneSubgroup F G).locallyCompactSpace
  let : μ₁.IsHaarMeasure := hμ₁
  let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F G) :=
    isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let cH := Measure.haarScalarFactor μ₁ (Measure.haar : Measure A₁)
  have hμQ : μQ = cH • normOneRationalQuotientHaarMeasure F G := by
    change LeftCosetSpace.discreteQuotientMeasure Γ₁ (isDiscrete_rationalNormOneSubgroup F G) μ₁ = _
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ₁ (Measure.haar : Measure A₁)]
    simp only [normOneRationalQuotientHaarMeasure, LeftCosetSpace.haarQuotientMeasure,
      LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.quotientMeasure, Measure.restrict_smul,
      Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable, cH]
  let : IsFiniteMeasure μQ := hμQ ▸ inferInstance
  let A₀ : ℝ := (B : ℝ) * c₀ ^ (p - (n₀ : ℝ)) / c₀
  have hA₀ : 0 ≤ A₀ :=
    div_nonneg (mul_nonneg B.coe_nonneg (Real.rpow_nonneg hc₀.le _)) hc₀.le
  refine ⟨ops, μQ.real univ ^ (2⁻¹ : ℝ) * A₀,
    mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) hA₀,
    fun φ hcr Bw hBw0 hBw Tp hTp => ?_⟩
  have hcont : Continuous φ := continuous_of_isNormOneCr atlas ho hcr
  have hloc := normOneTruncation_locallyBounded hG hi D hK hρ Tp
    (fun f hf => ((hAdj Tp fun β hβ => (le_max_right _ _).trans_lt (hReg Tp hTp β hβ)).1 f hf).1)
    hcont.measurable (fun C hC => by
      obtain ⟨M, hM⟩ := (hC.image hcont.norm).bddAbove
      exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩)
    (fun delta hdelta y => hcr.1 ⟨delta, hdelta⟩ y)
  let M : ℝ := (∑ X ∈ ops, Bw X) * c₀ ^ (p - (n₀ : ℝ))
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg hBw0) (Real.rpow_nonneg hc₀.le _)
  have hsup : (⨆ y : A₁, ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) *
      ∑ X ∈ ops, ENNReal.ofReal ‖normOneDifferential atlas X φ y‖) ≤ ENNReal.ofReal M := by
    refine iSup_le fun y => ?_
    have hy : 0 < H y := hc₀.trans_le (hc₀le y)
    have hterm (X : NormOneDifferentialWord e) (hX : X ∈ ops) :
        ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) *
          ENNReal.ofReal ‖normOneDifferential atlas X φ y‖ ≤
        ENNReal.ofReal (Bw X * c₀ ^ (p - (n₀ : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H y ^ (-(n₀ : ℝ)) * (Bw X * H y ^ p) :=
          mul_le_mul_of_nonneg_left (hBw X hX y) (Real.rpow_nonneg hy.le _)
        _ = Bw X * H y ^ (p - (n₀ : ℝ)) := by
          rw [Real.rpow_sub hy, div_eq_mul_inv, ← Real.rpow_neg hy.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀ (hc₀le y) hpn₀) (hBw0 X hX)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun X hX => mul_nonneg (hBw0 X hX) (Real.rpow_nonneg hc₀.le _),
      ← Finset.sum_mul]
  let M₀ : ℝ := A₀ * ∑ X ∈ ops, Bw X
  have hM₀ : (B : ℝ) * M / c₀ = M₀ := by
    simp only [M, M₀, A₀]
    ring
  have hSiegel (y : A₁) (hy : (y : A) ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁) :
      ‖normOneTruncation hG hi D hK hρ Tp φ y‖ ≤ M₀ := by
    rw [← hM₀]
    have hcr' : ∀ _ : PUnit.{1}, IsNormOneCr atlas r K₀ hc φ := fun _ =>
      ⟨hcr.1, hcr.2.1, fun g => (hcr.2.2 g).of_le (by exact_mod_cast le_top)⟩
    have hTp' : ∀ β ∈ simpleRelativeRoots i ν, cEst < eval T β Tp :=
      fun β hβ => (le_max_left _ _).trans_lt (hReg Tp hTp β hβ)
    obtain ⟨-, hineq⟩ := hEst Tp hTp hTp' PUnit.{1} (Measure.dirac PUnit.unit)
      (fun _ => φ) hcr' (hcont.measurable.comp measurable_snd) y hy
    simp only [lintegral_dirac, Nat.cast_one, Real.rpow_one] at hineq
    have h := hineq.trans (mul_le_mul' le_rfl hsup)
    rw [← ENNReal.ofReal_mul (le_trans hc₀.le (hc₀le y)), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul B.coe_nonneg] at h
    have hb := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg B.coe_nonneg hM)).mp h
    apply (le_div_iff₀' hc₀).mpr
    exact (mul_le_mul_of_nonneg_right (hc₀le y) (norm_nonneg _)).trans hb
  have hbound (g : A₁) : ‖normOneTruncation hG hi D hK hρ Tp φ g‖ ≤ M₀ := by
    let Δ := simpleFinset ν hG hi
    have hcov := hcover Δ (Finset.mem_powerset.mpr (subset_refl Δ))
    have hg : (g : A) ∈
        (parabolicRationalImage (Standard.parabolicHom i ν (Δ : Set (characterLattice T))) : Set A) *
          siegelSet hi hK hρ C Δ T₁ := hcov.symm ▸ mem_univ _
    obtain ⟨a, ha, y, hy, hay⟩ := Set.mem_mul.mp hg
    have haΓ : a ∈ Γ := by
      obtain ⟨b, -, rfl⟩ := ha
      exact b.2
    have ha₁ : a ∈ A₁ := rationalSubgroup_le_normOneSubgroup F G haΓ
    have hy₁ : y ∈ A₁ := ((A₁).mul_mem_cancel_left ha₁).mp (hay.symm ▸ g.2)
    let a₁ : A₁ := ⟨a, ha₁⟩
    have haΓ₁ : a₁ ∈ Γ₁ := by
      obtain ⟨delta, hdelta⟩ := haΓ
      exact ⟨delta, Subtype.ext hdelta⟩
    have hg₁ : a₁ * (⟨y, hy₁⟩ : A₁) = g := Subtype.ext hay
    rw [← hg₁, hloc.2.2 a₁ haΓ₁]
    exact hSiegel ⟨y, hy₁⟩ hy
  let f (q : Q₁) := normOneTruncation hG hi D hK hρ Tp φ q.out
  have hf : Measurable f :=
    LeftCosetSpace.measurable_out_of_invariant_complex Γ₁ hloc.1 hloc.2.2
  have hLp : MemLp f 2 μQ := MemLp.of_bound hf.aestronglyMeasurable M₀
    (Filter.Eventually.of_forall fun q => hbound q.out)
  refine ⟨hLp, ?_⟩
  have hM₀0 : 0 ≤ M₀ := mul_nonneg hA₀ (Finset.sum_nonneg hBw0)
  calc
    eLpNorm f 2 μQ ≤ μQ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M₀ :=
      eLpNorm_le_of_ae_bound hf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => hbound q.out)
    _ = ENNReal.ofReal (μQ.real univ ^ (2⁻¹ : ℝ) * A₀ * ∑ X ∈ ops, Bw X) := by
      rw [← ofReal_measureReal (measure_ne_top μQ univ), ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _), mul_assoc]

end Langlands.Global.ArthurTruncation
