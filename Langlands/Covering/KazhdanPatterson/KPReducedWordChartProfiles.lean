import Langlands.Covering.KazhdanPatterson.KPSimpleRootChamberProfiles
import Langlands.Covering.KazhdanPatterson.KPWeightedChartProduct
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Covering.GenuineBorelIntertwiningComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Weighted chart profiles along a reduced word -/

noncomputable section

open Function MeasureTheory NumberField Set Filter
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K]
  {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E∞" => kpPureArchimedeanSubgroup D
local notation "Places" => ArchimedeanPlaceIndex K
local notation "W" => ℝ × ℝ
local notation "V" => Fin r → ℂ
local notation "Ω" => kpPowerCenterPreimage D c →* ℂˣ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "I" => borelIntertwiningIntegral U
local notation "N" => kpNormalizedIntertwining D hOpen hπ hA σ hσ
local notation "coords" => archimedeanGLCoordinates K r
local notation "pr∞" => AdelicGL.infinite K r
local notation "prf" => AdelicGL.finite K r

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : MeasurableSpace (FiniteAdeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
private local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩

/-- A finite family of rank-one parameters labeled by archimedean places,
with repetitions allowed, and a single lifted chart on the product domain.
The finite anchors and coefficients depend on the base evaluation point, and
the coefficients may also depend on the spectral parameter. -/
structure KPReducedWordChartProfiles where
  convergenceGap : ℝ
  factors : Type u
  [factorFintype : Fintype factors]
  place : factors → Places
  parameter : factors → V → ℂ
  entire : ∀ i, Differentiable ℂ (parameter i)
  chart : C(factors → W, E)
  finiteProjection : ∀ y, prf (p (chart y)) = 1
  smoothProjection : ContMDiff 𝓘(ℝ, factors → W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
    (fun y => coords (pr∞ (p (chart y))))
  indices : Type
  [indexFintype : Fintype indices]
  anchor : E → indices → E
  coefficient : V → E → indices → ℂ

attribute [instance] KPReducedWordChartProfiles.factorFintype KPReducedWordChartProfiles.indexFintype

private theorem regularParameter_pair {R : ℝ} (hR : 0 ≤ R) {ν : V}
    (hν : IsKPRegularParameter R ν) {i j : Fin r} (hij : i < j) :
    R < (ν i).re - (ν j).re := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | h m ih =>
    have hij' : i.val < j.val := hij
    let k : Fin r := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by
      dsimp [k]
      omega
    have hkj := hν k j hk.symm
    by_cases he : i = k
    · simpa only [he] using hkj
    · have hne := Fin.val_ne_of_ne he
      have hik : i < k := by
        change i.val < k.val
        omega
      have hik' := ih k.val (by omega) hik rfl
      linarith

private theorem exists_ordered_simpleReflection_mul {w : Equiv.Perm (Fin r)} (hw : w ≠ 1) :
    ∃ (i j : Fin r) (_hij : i.val + 1 = j.val) (v : Equiv.Perm (Fin r)),
      w = simpleReflection i j * v ∧
      permutationInversionCount r v < permutationInversionCount r w ∧
      permutationInversionCount r (simpleReflection i j * v) =
        permutationInversionCount r (simpleReflection i j) + permutationInversionCount r v ∧
      v⁻¹ i < v⁻¹ j := by
  obtain ⟨i, j, hij, hdesc⟩ := PositiveSpherical.exists_adjacent_descent
    (show w⁻¹ ≠ 1 from fun h => hw (inv_eq_one.mp h))
  let s := simpleReflection i j
  let v := s * w
  have hv : w = s * v := by
    simp [v, s, simpleReflection, ← mul_assoc, Equiv.swap_mul_self]
  have hv' : v⁻¹ = w⁻¹ * Equiv.swap i j := by
    simp only [v, s, simpleReflection, mul_inv_rev, Equiv.swap_inv]
  have hlen : permutationInversionCount r v + 1 = permutationInversionCount r w := by
    rw [← permutationInversionCount_inv v, ← permutationInversionCount_inv w, hv']
    exact permutationInversionCount_mul_simpleReflection hij.symm hdesc
  refine ⟨i, j, hij.symm, v, hv, by omega, ?_, ?_⟩
  · rw [← hv, permutationInversionCount_simpleReflection hij.symm]
    omega
  · simpa only [hv', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hdesc

omit [NumberField K] in
private theorem weightedChartIntegral_sum_mul {L T : Type*} [Fintype L] [Fintype T]
    (v : L → Places) (t : L → ℂ) (ht : ∀ i, 0 < (t i).re)
    (a : T → ℂ) (F : T → (L → W) → ℂ) (hF : ∀ j, Continuous (F j)) :
    kpWeightedChartIntegral v t (fun y => ∑ j, a j * F j y) =
      ∑ j, a j * kpWeightedChartIntegral v t (F j) := by
  let wt (x : ∀ i, archimedeanPlaceScalar K (v i)) :=
    ∏ i, kpRankOneChartWeight (v i) (t i) (x i)
  let y (x : ∀ i, archimedeanPlaceScalar K (v i)) :=
    fun i => kpRankOneChartCoordinate (v i) (x i)
  change (∫ x, wt x * (∑ j, a j * F j (y x)) ∂Measure.pi (fun _ => volume)) = _
  have h (x) : wt x * (∑ j, a j * F j (y x)) = ∑ j, a j * (wt x * F j (y x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [h]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_kpWeightedChartIntegral v t ht (hF j)).const_mul (a j))]
  simp_rw [integral_const_mul]
  rfl

private theorem restore_intertwining_weight (μ : Measure (Adeles K)) (w : Equiv.Perm (Fin r))
    (G : E → ℂ) (ν : V) :
    flatBorelFamily p (N μ w G ν) (kpWeylParameter w ν) = I μ w G := by
  funext g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  rw [isFlatBorelFamily_flatBorelFamily p _ _ _ _ ht,
    borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ _ _ _ ht]
  rfl

include hOpen hπ hA hσ in
/-- The unnormalized chamber integral has a finite weighted-chart expansion
uniform for sections of a fixed character and level. The corresponding
height-normalized integral preserves the level and has the conjugate character. -/
theorem exists_kpReducedWordChartProfiles [Finite A]
    {ε : A →* ℂˣ} {ω₀ : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
    (hCoroot : ∀ (i j : Fin r) (hij : i ≠ j), ∃ η : Ideles K →* kpPowerCenterPreimage D c,
      ∀ a, η a = kpAdelicPowerCoroot D c hij a)
    (J : Subgroup E) (hJ : ∀ᶠ k in 𝓝 (1 : E), pr∞ (p k) = 1 → k ∈ J)
    (hJstd : ∀ k : J, p k.val ∈ standardCompact K r)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (μFin : Measure (FiniteAdeles K)) [SigmaFinite μFin] [NeZero μFin]
    {bScale : ℝ≥0} (hc : 0 < bScale)
    (hSplit : μ.map (adeleCoordinateSplit K) = bScale • (infiniteAdeleLebesgue K).prod μFin)
    (w : Equiv.Perm (Fin r)) :
    ∃ P : KPReducedWordChartProfiles D,
      (∀ ν : V, IsKPRegularParameter P.convergenceGap ν → ∀ i, 0 < (P.parameter i ν).re) ∧
      ∀ f ∈ S ω₀, (∀ (k : J) g, f (g * k.val) = f g) →
        ∀ ν ∈ kpEisensteinConvergenceSet l, IsKPRegularParameter P.convergenceGap ν →
          N μ w (flatBorelFamily p f ν) ν ∈ S (kpEisensteinWeylCharacter D c σ hσ w ω₀) ∧
          (∀ (k : J) g, N μ w (flatBorelFamily p f ν) ν (g * k.val) =
            N μ w (flatBorelFamily p f ν) ν g) ∧
          ∀ (g : E) (q : E∞), I μ w (flatBorelFamily p f ν) (q.val * g) =
            ∑ j, P.coefficient ν g j * kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
              (fun y => flatBorelFamily p f ν (P.chart y * q.val * P.anchor g j)) := by
  let := D.adelic_isTopologicalGroup hOpen
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  let := hμ.1
  have hn := Nat.pos_of_neZero n
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D
  have hpow : ∀ z ∈ (p).ker, z ^ n = 1 := fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let lift := (borelUnipotentSplitting hcent hpow hn hsurj).val
  have hlift : IsCompatibleBorelLift U lift := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  induction hm : permutationInversionCount r w using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hw : w = 1
    · subst w
      let P : KPReducedWordChartProfiles D := {
        convergenceGap := 0
        factors := ULift.{u} Empty
        place := fun i => isEmptyElim i
        parameter := fun i => isEmptyElim i
        entire := fun i => isEmptyElim i
        chart := ⟨fun _ => 1, continuous_const⟩
        finiteProjection := fun _ => by simp
        smoothProjection := by
          change ContMDiff 𝓘(ℝ, ULift.{u} Empty → W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
            (fun _ => coords (pr∞ (p 1)))
          exact contMDiff_const
        indices := Unit
        anchor := fun g _ => g
        coefficient := fun _ _ _ => 1 }
      refine ⟨P, (fun _ _ i => isEmptyElim i), ?_⟩
      intro f hf hfix ν _ _
      have hN : N μ 1 (flatBorelFamily p f ν) ν = f := by
        funext g
        obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
        have h := borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ
          μ 1 (flatBorelFamily p f ν) ν ht
        rw [borelIntertwiningIntegral_one U μ, isFlatBorelFamily_flatBorelFamily p f ν g t ht] at h
        have h' : (fun i => ν ((1 : Equiv.Perm (Fin r))⁻¹ i)) = ν := by simp
        rw [h'] at h
        exact (mul_left_cancel₀ (borelHeightCharacter_ne_zero ν t) h).symm
      rw [hN, kpEisensteinWeylCharacter_one]
      refine ⟨hf, hfix, fun g q => ?_⟩
      rw [borelIntertwiningIntegral_one]
      change _ = ∑ _ : Unit, 1 * kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
        (fun y => flatBorelFamily p f ν (P.chart y * q.val * g))
      rw [kpWeightedChartIntegral_of_isEmpty _ _ _ (fun _ => 0)]
      simp [P]
    · obtain ⟨i, j, hij, v, rfl, hv, hlen, horder⟩ := exists_ordered_simpleReflection_mul hw
      let s := simpleReflection i j
      obtain ⟨P, hPpos, hP⟩ := ih _ (hm ▸ hv) v rfl
      let e := kpSimpleRootEmbedding hij
      obtain ⟨η, hη⟩ := hCoroot (e 1) (e 0) (e.injective.ne one_ne_zero)
      obtain ⟨Q, hQpos, hQ⟩ := exists_kpSimpleRootChamberProfiles D c hOpen hπ hA σ hσ hij
        (IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω v)
        (IsKPEisensteinExponent.weyl D c σ hσ hl v) η hη J hJ hJstd μ hμ μFin hc hSplit
      let t (j : Places) (ν : V) := kpRankOneChartParameter e j (Q.shift j) (kpWeylParameter v ν)
      let B := kpArchimedeanChartProduct D (fun j => Q.chart j)
      have hB := continuous_kpArchimedeanChartProduct D _ (fun j => (Q.chart j).continuous)
      have hBf := finite_projection_kpArchimedeanChartProduct D _ Q.finiteProjection
      have hBs := contMDiff_kpArchimedeanChartProduct D _ Q.smoothProjection
      let a (y : P.factors ⊕ Places → W) : P.factors → W := y ∘ Sum.inl
      let b (y : P.factors ⊕ Places → W) : Places → W := y ∘ Sum.inr
      have ha : ContDiff ℝ ∞ a := contDiff_pi.mpr fun i =>
        contDiff_apply ℝ (fun _ : P.factors ⊕ Places => W) (Sum.inl i)
      have hb : ContDiff ℝ ∞ b := contDiff_pi.mpr fun i =>
        contDiff_apply ℝ (fun _ : P.factors ⊕ Places => W) (Sum.inr i)
      let T : KPReducedWordChartProfiles D := {
        convergenceGap := max P.convergenceGap (max 0 Q.convergenceGap)
        factors := P.factors ⊕ Places
        place := Sum.elim P.place id
        parameter := Sum.elim P.parameter t
        entire := Sum.rec P.entire (fun j =>
          (differentiable_kpRankOneChartParameter e j (Q.shift j)).comp
            (differentiable_pi.mpr fun k => differentiable_apply (v⁻¹ k)))
        chart := ⟨fun y => P.chart (a y) * B (b y),
          (P.chart.continuous.comp ha.continuous).mul (hB.comp hb.continuous)⟩
        finiteProjection := fun y => by
          change prf (p (P.chart (a y) * B (b y))) = 1
          rw [map_mul, map_mul, P.finiteProjection, hBf, mul_one]
        smoothProjection := by
          change ContMDiff 𝓘(ℝ, P.factors ⊕ Places → W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
            (fun y => coords (pr∞ (p (P.chart (a y) * B (b y)))))
          simp only [map_mul]
          exact (P.smoothProjection.comp ha.contMDiff).mul (hBs.comp hb.contMDiff)
        indices := Fin Q.count × P.indices
        anchor := fun g jk => P.anchor (Q.anchor g jk.1) jk.2
        coefficient := fun ν g jk =>
          Q.coefficient (kpWeylParameter v ν) g jk.1 * P.coefficient ν (Q.anchor g jk.1) jk.2 }
      have hG₁ (ν : V) (hν : IsKPRegularParameter T.convergenceGap ν) :
          IsKPRegularParameter P.convergenceGap ν :=
        IsKPRegularParameter.mono (le_max_left _ _) hν
      have hG₂ (ν : V) (hν : IsKPRegularParameter T.convergenceGap ν) :
          Q.convergenceGap < ((kpWeylParameter v ν) i).re - ((kpWeylParameter v ν) j).re :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
          (regularParameter_pair (le_trans (le_max_left _ _) (le_max_right _ _)) hν horder)
      refine ⟨T, fun ν hν => Sum.rec (hPpos ν (hG₁ ν hν)) (hQpos _ (hG₂ ν hν)), ?_⟩
      intro f hf hfix ν hνc hν
      let F := flatBorelFamily p f ν
      let f₁ := N μ v F ν
      have hξ := hG₂ ν hν
      obtain ⟨hf₁, hfix₁, hI₁⟩ := hP f hf hfix ν hνc (hG₁ ν hν)
      obtain ⟨hf₂, hfix₂, hI₂⟩ := hQ f₁ hf₁ hfix₁ (kpWeylParameter v ν) hξ
      have hrestore : flatBorelFamily p f₁ (kpWeylParameter v ν) = I μ v F :=
        restore_intertwining_weight D hOpen hπ hA σ hσ μ v F ν
      have hcomp (g : E) : I μ (s * v) F g = I μ s (I μ v F) g :=
        borelIntertwiningIntegral_mul_of_add U hn hcent hpow lift hlift μ hlen F g
          ((kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ
            hω hl hf (isFlatBorelFamily_flatBorelFamily p f) hνc g).1 _)
      have hN : N μ (s * v) F ν =
          N μ s (flatBorelFamily p f₁ (kpWeylParameter v ν)) (kpWeylParameter v ν) := by
        change flatBorelFamily p (I μ (s * v) F) (-kpWeylParameter (s * v) ν) =
          flatBorelFamily p (I μ s (flatBorelFamily p f₁ (kpWeylParameter v ν)))
            (-kpWeylParameter s (kpWeylParameter v ν))
        rw [funext hcomp, hrestore, kpWeylParameter_mul]
      rw [hN, kpEisensteinWeylCharacter_mul]
      refine ⟨hf₂, hfix₂, fun g q => ?_⟩
      rw [hcomp, ← hrestore, hI₂, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j' _
      let L (y : Places → W) : E∞ := ⟨B y * q.val, by
        change prf (p (B y * q.val)) = 1
        rw [map_mul, map_mul, hBf, one_mul]
        exact q.property⟩
      let Φ (k : P.indices) (x : P.factors ⊕ Places → W) :=
        F (T.chart x * q.val * T.anchor g (j', k))
      have hFc : Continuous F :=
        continuous_flatBorelFamily_apply (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
          hf.1.1 ν
      have hΦ (k : P.indices) : Continuous (Φ k) :=
        hFc.comp ((T.chart.continuous.mul continuous_const).mul continuous_const)
      have h₁ := hPpos ν (hG₁ ν hν)
      have h₂ := hQpos _ hξ
      have hAm (y : Places → W) :
          flatBorelFamily p f₁ (kpWeylParameter v ν) (B y * q.val * Q.anchor g j') =
            ∑ k, P.coefficient ν (Q.anchor g j') k *
              kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
                (fun x => Φ k (Sum.elim x y)) := by
        rw [hrestore, show B y * q.val * Q.anchor g j' = (L y).val * Q.anchor g j' from rfl, hI₁]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        apply congrArg (kpWeightedChartIntegral P.place (fun i => P.parameter i ν))
        funext x
        change F (P.chart x * (B y * q.val) * P.anchor (Q.anchor g j') k) =
          F ((P.chart x * B y) * q.val * P.anchor (Q.anchor g j') k)
        rw [mul_assoc (P.chart x) (B y) q.val]
      change Q.coefficient _ _ _ *
        kpWeightedChartIntegral id (fun j => t j ν) (fun y =>
          flatBorelFamily p f₁ (kpWeylParameter v ν) (B y * q.val * Q.anchor g j')) = _
      let coeff := P.coefficient ν (Q.anchor g j')
      let Ψ (x : P.factors ⊕ Places → W) := ∑ k, coeff k * Φ k x
      have hΨ : Continuous Ψ := continuous_finsetSum _ (fun k _ => (hΦ k).const_mul _)
      have hblock (y : Places → W) : Continuous (fun x : P.factors → W => Sum.elim x y) :=
        continuous_pi fun i => by cases i with
          | inl i => exact continuous_apply i
          | inr i => exact continuous_const
      have hAm' (y : Places → W) :
          flatBorelFamily p f₁ (kpWeylParameter v ν) (B y * q.val * Q.anchor g j') =
            kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
              (fun x => Ψ (Sum.elim x y)) :=
        (hAm y).trans (weightedChartIntegral_sum_mul P.place _ h₁ coeff _
          (fun k => (hΦ k).comp (hblock y))).symm
      simp_rw [hAm']
      rw [← kpWeightedChartIntegral_sum P.place id _ _ h₁ h₂ hΨ]
      have hparams : Sum.elim (fun i => P.parameter i ν) (fun j => t j ν) =
          (fun i => T.parameter i ν) := by
        funext i
        cases i <;> rfl
      rw [hparams]
      change Q.coefficient _ _ _ * kpWeightedChartIntegral T.place (fun i => T.parameter i ν)
        (fun y => ∑ k, coeff k * Φ k y) = _
      have hTpos (i) : 0 < (T.parameter i ν).re := Sum.rec h₁ h₂ i
      rw [weightedChartIntegral_sum_mul T.place _ hTpos coeff Φ hΦ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (mul_assoc _ _ _).symm

end Langlands.KazhdanPatterson
