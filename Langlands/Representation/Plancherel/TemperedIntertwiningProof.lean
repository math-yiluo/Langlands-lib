import Langlands.Representation.Plancherel.TemperedIntertwiningStatement
import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof
import Langlands.Representation.Plancherel.StandardIntertwiningCoveredSourceComposition
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientRapidDecay
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeIwasawaWeightProof

/-! # Tempered convergence by restriction of the opposite Iwasawa bound -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TensorProduct Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Plancherel

open Aubert.General Induction StandardIntertwining MatrixRepresentation
open StandardIntertwining.OrderedSubgroupFactorization Haar

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

namespace TemperedIntegral

/-- If `f(x)` is dominated by an integrable weight throughout `incl(x)K`,
integrate first over this coset. For each ambient point the overlap in the
subgroup has mass at most that of the compact preimage of `K`. -/
theorem integrable_of_compact_thickening
    {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {mu : Measure X} {ν : Measure Y} [IsHaarMeasure mu] [IsHaarMeasure ν]
    [SFinite mu] [SFinite ν]
    (incl : X →* Y) (hincl : IsClosedEmbedding incl)
    (K : OpenSubgroup Y) (hK : IsCompact (K : Set Y))
    {f : X → ℂ} (hf : Continuous f) {w : Y → ℝ} (hw : Integrable w ν)
    (hb : ∀ x k, k ∈ K → ‖f x‖ ≤ w (incl x * k)) : Integrable f mu := by
  let D (x : X) := (fun y : Y => (incl x)⁻¹ * y) ⁻¹' (K : Set Y)
  let d (x : X) (y : Y) := (D x).indicator (fun _ => ‖f x‖ₑ) y
  have hd : Measurable (Function.uncurry d) := by
    let S : Set (X × Y) := {z | (incl z.1)⁻¹ * z.2 ∈ K}
    have hS : MeasurableSet S := K.isOpen.measurableSet.preimage
      (((hincl.continuous.comp continuous_fst).inv.mul continuous_snd).measurable)
    exact ((hf.comp continuous_fst).measurable.enorm.indicator hS)
  have hmass (x : X) : ∫⁻ y, d x y ∂ν = ‖f x‖ₑ * ν K := by
    have hD : MeasurableSet (D x) := K.isOpen.measurableSet.preimage
      (continuous_const.mul continuous_id).measurable
    dsimp only [d]
    rw [lintegral_indicator_const hD, measure_preimage_mul]
  let L := incl ⁻¹' (K : Set Y)
  have hL : mu L ≠ ∞ := (hincl.isCompact_preimage hK).measure_lt_top.ne
  have hover (y : Y) : (∫⁻ x, d x y ∂mu) ≤ ‖w y‖ₑ * mu L := by
    by_cases he : ∃ a, y ∈ D a
    · obtain ⟨a, ha⟩ := he
      let T := (fun x : X => a⁻¹ * x) ⁻¹' L
      calc
        _ ≤ ∫⁻ x, T.indicator (fun _ => ‖w y‖ₑ) x ∂mu := by
          apply lintegral_mono
          intro x
          by_cases hx : y ∈ D x
          · have hxT : x ∈ T := by
              change incl (a⁻¹ * x) ∈ K
              rw [map_mul, map_inv]
              change (incl a)⁻¹ * y ∈ K at ha
              change (incl x)⁻¹ * y ∈ K at hx
              simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using!
                K.mul_mem ha (K.inv_mem hx)
            rw [Set.indicator_of_mem hxT]
            dsimp only [d]
            rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
            have h := hb x ((incl x)⁻¹ * y) hx
            rw [mul_inv_cancel_left] at h
            exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))
          · simp only [d, Set.indicator_of_notMem hx, zero_le]
        _ ≤ ‖w y‖ₑ * mu T := lintegral_indicator_const_le T _
        _ = _ := by rw [show mu T = mu L from measure_preimage_mul mu _ _]
    · push Not at he
      simp [d, he]
  have hfin : (∫⁻ x, ‖f x‖ₑ ∂mu) * ν K < ∞ := by
    rw [← lintegral_mul_const' (ν K) (fun x => ‖f x‖ₑ) hK.measure_lt_top.ne]
    simp_rw [← hmass]
    rw [lintegral_lintegral_swap hd.aemeasurable]
    refine (lintegral_mono hover).trans_lt ?_
    rw [lintegral_mul_const' _ _ hL]
    exact ENNReal.mul_lt_top hw.hasFiniteIntegral (lt_top_iff_ne_top.mpr hL)
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hpos := K.isOpen.measure_pos ν ⟨1, K.one_mem⟩
  change (∫⁻ x, ‖f x‖ₑ ∂mu) < ∞
  by_contra! h
  rw [top_unique h, ENNReal.top_mul hpos.ne'] at hfin
  exact lt_irrefl _ hfin

open QuotientIntegration in
/-- A bound on compact translates of the complementary subgroup gives
integrability on the actual left quotient equipped with its right invariant measure. -/
theorem integrable_chart
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [SecondCountableTopology Γ] [T2Space Γ]
    {P V U U' M : Subgroup Γ} {a b : Γ}
    (hc : IsOpenCellContraction P V U U' M a b)
    (hV : IsClosed (V : Set Γ)) (hU' : IsClosed (U' : Set Γ))
    (hcover : ∀ v : V, ∃ C : OpenSubgroup V, IsCompact (C : Set V) ∧ v ∈ C)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (QuotientSpace (U := U) U')]
    [BorelSpace (QuotientSpace (U := U) U')]
    (ν : Measure (QuotientSpace (U := U) U')) [ν.Regular]
    (hinv : ∀ g : U', MeasurePreserving (rightTranslate (U.subgroupOf U') g) ν ν)
    {f : QuotientSpace (U := U) U' → ℂ} (hf : Continuous f)
    {w : V → ℝ} (hw : Integrable w (subgroupCompactOpenHaar K hK V hV))
    (hb : ∀ (x : V.subgroupOf U') (k : V), (k : Γ) ∈ K →
      ‖f (hc.quotientChart x)‖ ≤ w (intersectionSourceHom V U' x * k)) :
    Integrable f ν := by
  let H := V.subgroupOf U'
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  have hi := intersectionSourceHom_isClosedEmbedding V U' hV hU'
  let : LocallyCompactSpace H := hi.locallyCompactSpace
  let : SecondCountableTopology V := hV.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  let m := sourceIntersectionHaar K hK V U' hV hU'
  have : m.IsMulRightInvariant :=
    sourceIntersectionHaar_rightInvariant_of_cover K hK V U' hV hU' hcover
  let c := hc.quotientChart
  have hfm : Integrable (f ∘ c) m := by
    exact integrable_of_compact_thickening (intersectionSourceHom V U') hi
      (K.comap V.subtype continuous_subtype_val)
      (hV.isClosedEmbedding_subtypeVal.isCompact_preimage hK)
      (hf.comp c.continuous) hw hb
  let n := Measure.map c.symm ν
  have : n.Regular := Measure.Regular.map c.symm
  have : n.IsMulRightInvariant :=
    isMulRightInvariant_map_factorQuotientHomeomorph_symm (U.subgroupOf U') H
      hc.productHomeomorph (fun _ => rfl) ν hinv
  have hn : n = haarScalarFactor n.inv m • m.inv := by
    calc
      n = n.inv.inv := (Measure.inv_inv n).symm
      _ = (haarScalarFactor n.inv m • m).inv :=
        congrArg Measure.inv (isMulLeftInvariant_eq_smul_of_regular n.inv m)
      _ = _ := by rw [Measure.inv_def, Measure.map_smul _ measurable_inv.aemeasurable,
        ← Measure.inv_def]
  have hfn : Integrable (f ∘ c) n := by
    rw [hn, isMulLeftInvariant_eq_smul_of_regular m.inv m]
    exact hfm.smul_measure_nnreal.smul_measure_nnreal
  have h := (integrable_map_equiv c.symm.toMeasurableEquiv (f ∘ c)).1 hfn
  simpa [Function.comp_def] using h

/-- One positive power of the matrix norm absorbs arbitrary polynomial growth
in its logarithm, even if the available exponent is the reciprocal of a large integer. -/
theorem log_decay {k : ℕ} (hk : 0 < k) {C : ℝ} (_hC : 0 < C) (t : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ y X : ℝ, 0 < y → 1 ≤ X → y ^ k * X ≤ C →
      y ≤ E * (1 + Real.log X) ^ (-t) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨D, hD, hb⟩ := exists_exp_neg_le_rpow (inv_pos.mpr hk') t
  refine ⟨Real.exp (Real.log C / k) * D, mul_nonneg (Real.exp_nonneg _) hD,
    fun y X hy hX h => ?_⟩
  have hX' : 0 < X := zero_lt_one.trans_le hX
  have hlog := Real.log_le_log (mul_pos (pow_pos hy k) hX') h
  rw [Real.log_mul (pow_pos hy k).ne' hX'.ne', Real.log_pow] at hlog
  have hle : Real.log y ≤ Real.log C / k + -((k : ℝ)⁻¹ * Real.log X) := by
    rw [inv_mul_eq_div, ← sub_eq_add_neg, ← sub_div, le_div_iff₀ hk']
    linarith
  calc
    _ = Real.exp (Real.log y) := (Real.exp_log hy).symm
    _ ≤ _ := Real.exp_le_exp.mpr hle
    _ = _ := Real.exp_add _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hb _ (Real.log_nonneg hX)) (Real.exp_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Apply temperedness to the finitely many values of a section on the compact.
The twist absorbs each of their polynomial exponents separately. -/
theorem scalar_bound
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
    [NonarchimedeanGroup Γ] {P M U U' : Subgroup Γ}
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set Γ))
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (π : SmoothRep.{0, u, uV} ℂ M) (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M))
    (Ξ τ : M → ℝ) (hΞ : ∀ m, 0 ≤ Ξ m) (hτ : ∀ m, 0 ≤ τ m)
    (ht : HasTemperedCoefficients Ξ τ π.representation)
    (σ : QuotientSpace (U := U) U' → U') (hσ : ∀ x, Quotient.mk _ (σ x) = x)
    (hd : ∀ t : ℝ, ∃ E : ℝ, 0 ≤ E ∧ ∀ x (p : P) (k : K),
      ((σ x : U') : Γ) = (p : Γ) * (k : Γ) →
      ‖(χ (h.projection p) : ℂ)‖ ≤ E * (1 + τ (h.projection p)) ^ (-t))
    (e : ℝ) (f : (DynamicNormalization.leviTwistedInductionFunctor h hU).obj (π.twist χ hχ))
    (ℓ : SmoothDual (π.twist χ hχ).representation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (p : P) (k : K), ((σ x : U') : Γ) = (p : Γ) * (k : Γ) →
      ‖ℓ.val (integrand h hU U' (π.twist χ hχ) 1 f x)‖ ≤
        C * (‖(HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer
          (h.projection p) : ℂ)‖ * Ξ (h.projection p) * (1 + τ (h.projection p)) ^ (-e)) := by
  let W := π.twist χ hχ
  let ℓ₀ := smoothContragredientTwistEquiv χ π.representation hχ ℓ
  let v : K → W := fun k => eval P (leviInflatedInducingRepresentation h hU W) f (k : Γ)
  have hv : (Set.range v).Finite := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact ((eval_isLocallyConstant P (leviInflatedInducingRepresentation h hU W) f).comp_continuous
      continuous_subtype_val).range_finite
  have hcoeff (w : W) : ∃ D : ℝ, ∀ x (p : P) (k : K),
      ((σ x : U') : Γ) = (p : Γ) * (k : Γ) →
      ‖ℓ.val (W.representation (h.projection p) w)‖ ≤
        D * (Ξ (h.projection p) * (1 + τ (h.projection p)) ^ (-e)) := by
    obtain ⟨c, r, hc⟩ := ht w ℓ₀
    obtain ⟨E, _, hE⟩ := hd (r + e)
    refine ⟨E * c, fun x p k he => ?_⟩
    let m := h.projection p
    have hpos : 0 < 1 + τ m := add_pos_of_pos_of_nonneg zero_lt_one (hτ m)
    change ‖ℓ₀.val ((χ m : ℂ) • π.representation m w)‖ ≤ E * c * (Ξ m * (1 + τ m) ^ (-e))
    rw [map_smul, norm_smul]
    refine (mul_le_mul (hE x p k he) (hc m) (norm_nonneg _) ((norm_nonneg _).trans
      (hE x p k he))).trans_eq ?_
    have heq : (1 + τ m) ^ (-(r + e)) * (1 + τ m) ^ r = (1 + τ m) ^ (-e) := by
      rw [← Real.rpow_add hpos, show -(r + e) + r = -e by ring]
    change E * (1 + τ m) ^ (-(r + e)) * (c * Ξ m * (1 + τ m) ^ r) = _
    rw [← heq]
    ring
  choose d hd' using hcoeff
  obtain ⟨B, hB⟩ := (hv.image d).bddAbove
  let C := max 0 B
  refine ⟨C, le_max_left _ _, fun x p k he => ?_⟩
  let m := h.projection p
  have hb : ‖ℓ.val (W.representation m (v k))‖ ≤ C * (Ξ m * (1 + τ m) ^ (-e)) :=
    (hd' (v k) x p k he).trans (mul_le_mul_of_nonneg_right
      ((hB ⟨v k, ⟨k, rfl⟩, rfl⟩).trans (le_max_right _ _))
      (mul_nonneg (hΞ m) (Real.rpow_nonneg (add_nonneg zero_le_one (hτ m)) _)))
  rw [← hσ x, integrand_mk, mul_one, he,
    eval_covariant P (leviInflatedInducingRepresentation h hU W) f p (k : Γ)]
  change ‖ℓ.val ((HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer m : ℂ) •
    W.representation m (v k))‖ ≤ _
  rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by dsimp only [m]; ring)

section Character

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M G P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
  [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  (hLevi : l ≫ p = l' ≫ p')
  {n : U ⟶ P} (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
  {n' : U' ⟶ P'} (hn' : LeviSubgroup.IsGeometricUnipotentRadical n')
  {q : Q ⟶ G}
  (hQ : (Dynamic.parabolic
    (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
  {v : V ⟶ Q} (hv : LeviSubgroup.IsGeometricUnipotentRadical v)


variable {Ppt Upt U'pt : Subgroup (rationalPoints G)}
  (hPpt : Ppt = (SubgroupFunctor.range p).carrier (Over.mk (𝟙 _)))
  (hUpt : Upt = (SubgroupFunctor.range (n ≫ p)).carrier (Over.mk (𝟙 _)))
  (hU'pt : U'pt = (SubgroupFunctor.range (n' ≫ p')).carrier (Over.mk (𝟙 _)))

set_option hygiene false in
local notation "M₀" => parabolicLeviPointSubgroup p l
set_option hygiene false in
local notation "ν₀" => parabolicLeviRationalNormCharacters r

open WavePacketPairing

variable (hG : IsConnectedReductive G)

set_option hygiene false in
local notation "j₀" => temperedOppositeIndex hG r
set_option hygiene false in
local notation "e₀" => RepresentedParabolic.subgroupCongrContinuous (temperedOppositeIndex_levi hG r)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [IsAffine M.X.left] in
theorem opposite_hom :
    (CommGroupScheme.groupHom (-r.splitComponentCocharacter) ≫
      CommGroupScheme.groupHom r.data.f) ≫ r.data.i =
    Dynamic.inverseCocharacter (CommGroupScheme.groupHom r.splitComponentCocharacter ≫
      a ≫ l ≫ p) := by
  rw [Category.assoc, r.isCompatible.factor_comp, groupHom_neg_comp_eq_oppositeCocharacter]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [IsAffine M.X.left] in
theorem opposite_radical : radical j₀ = parabolicOppositeRadicalPoints r := by
  change (Dynamic.unipotent ((CommGroupScheme.groupHom (-r.splitComponentCocharacter) ≫
    CommGroupScheme.groupHom r.data.f) ≫ r.data.i)).rationalPoints = _
  rw [opposite_hom r]
  rfl

include hn hUpt in
omit [IsAffine M.X.left] in
set_option backward.isDefEq.respectTransparency.types false in
/-- The integrable opposite Iwasawa majorant at the identity, expressed with
the original Levi projection and the source parabolic's half modulus. -/
theorem exists_weight
    (h : IsSemidirectDecomposition Ppt M₀ Upt) (hU : IsClosed (Upt : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hKv : WeakExpansion.IsSpecialVertexCompact r.data.ν r.isCompatible.maximalSplit K)
    (s : SemistandardLeviCompactTrace j₀ K r.data.ν)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ) :
    ∃ d : ℝ, ∃ w : radical j₀ → ℝ,
      Integrable w (subgroupCompactOpenHaar K hK (radical j₀) (isClosed_radical j₀)) ∧
      ∀ (u : radical j₀) (b : Ppt) (k : K),
        (u : rationalPoints G) = (b : rationalPoints G) * (k : rationalPoints G) →
        ‖(HaarModulus.closedHalfCharacter Upt hU M₀ h.levi_le_normalizer
          (h.projection b) : ℂ)‖ * s.model.literalXi s.isCompact s.iwasawa ((e₀).symm (h.projection b)) *
          (1 + rationalHeight (F := F) ρ (h.projection b : rationalPoints G)) ^ (-d) ≤ w u := by
  let c : CocharacterPresentation hG j₀ :=
    ⟨RealTorusSpace.cocharacterMapInt r.data.f (-r.splitComponentCocharacter), rfl⟩
  have hc : c.hom = Dynamic.inverseCocharacter
      (CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p) := opposite_hom r
  have hrad : Upt = BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter c.hom) := by
    rw [hc, Dynamic.inverseCocharacter_inverseCocharacter, hUpt, r.range_comp_radical_eq hn]
  obtain ⟨d, hd⟩ := oppositeIwasawaLeviWeightIntegrability hG r.data.ν hK ρ
    r.isCompatible.maximalSplit r.isCompatible.generic hρ hKv j₀ c s
  obtain ⟨w, hw, hweight⟩ := hd 1
  refine ⟨d, w, hw, fun u b k he => ?_⟩
  let m := h.projection b
  let z := (e₀).symm m
  let y := (m : rationalPoints G)⁻¹ * (b : rationalPoints G)
  have hy : y ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter c.hom) := hrad.le (h.projection_inv_mul_mem b)
  have hfac : (z : rationalPoints G) * y * (k : rationalPoints G) = u := by
    change (m : rationalPoints G) * ((m : rationalPoints G)⁻¹ * (b : rationalPoints G)) *
      (k : rationalPoints G) = u
    rw [mul_inv_cancel_left, ← he]
  let z' : Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter c.hom) :=
    ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi c z.2⟩
  have hδ : HaarModulus.closedRestrictCharacter Upt hU M₀ h.levi_le_normalizer m =
      Jacquet.dynamicParabolicModulus (Dynamic.inverseCocharacter c.hom) z' :=
    Jacquet.closedRestrictCharacter_congr hrad _ _ h.levi_le_normalizer
      (Jacquet.dynamicLeviPoints_le_normalizer_radical (Dynamic.inverseCocharacter c.hom)) rfl
  have hhalf : (HaarModulus.closedHalfCharacter Upt hU M₀ h.levi_le_normalizer
      (h.projection b) : ℂ) = Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter c.hom) z' := by
    change (HaarModulus.closedHalfCharacter Upt hU M₀ h.levi_le_normalizer m : ℂ) = _
    simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
      Jacquet.positiveHalfCharacter_apply, Jacquet.dynamicHalfModulus, hδ]
  rw [hhalf]
  simpa only [one_mul] using! hweight u z y k hy k.2 hfac

include hLevi hn hQ hv in
/-- An arbitrary fixed shift of the powers of a strict character eventually
enters every threshold region. This also applies to the empty root set. -/
theorem eventually_region (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A))
    (χ shift : unramifiedCharacters ν₀)
    (hχ : χ ∈ parabolicPointUnramifiedIntertwiningRegion r B n q v 0) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, χ ^ k * shift ∈ parabolicPointUnramifiedIntertwiningRegion r B n q v R := by
  let hA := r.isCompatible.splitComponent.1.isSplitSubtorus.1
  let L (z : unramifiedCharacters ν₀) := SplitTorus.normalizedRealPart hA
    (z.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
  have hmul (x y : unramifiedCharacters ν₀) : L (x * y) = L x + L y :=
    SplitTorus.normalizedRealPart_mul hA
      (x.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
      (y.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))
  have hpow (k : ℕ) : L (χ ^ k) = k • L χ := by
    induction k with
    | zero =>
      rw [pow_zero, zero_smul]
      exact SplitTorus.normalizedRealPart_one hA
    | succ k ih => rw [pow_succ, hmul, ih, succ_nsmul]
  let S := {α ∈ relativeRoots (a ≫ l ≫ p) | 0 < latticePairing A α r.splitComponentCocharacter ∧
    latticePairing A α r'.splitComponentCocharacter < 0}
  have hS : S.Finite := (hA.finite_relativeRoots (a ≫ l ≫ p)).subset fun _ h => h.1
  have hall : ∀ᶠ k : ℕ in atTop, ∀ α ∈ S,
      R < B (L (χ ^ k * shift)) ((1 : ℝ) ⊗ₜ[ℤ] α) := by
    apply (eventually_all_finite hS).mpr
    rintro α ⟨hα, h1, h2⟩
    let β := (1 : ℝ) ⊗ₜ[ℤ] α
    have hpos : 0 < B (L χ) β :=
      (mem_parabolicPointUnramifiedIntertwiningRegion r r' hLevi hn hQ hv B 0 χ).mp hχ α hα h1 h2
    obtain ⟨j, hj⟩ := exists_nat_gt ((R - B (L shift) β) / B (L χ) β)
    filter_upwards [eventually_ge_atTop j] with k hk
    have hb := (div_lt_iff₀ hpos).mp (hj.trans_le (Nat.cast_le.mpr hk))
    change R < B (L (χ ^ k * shift)) β
    rw [hmul, hpow, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact sub_lt_iff_lt_add.mp hb
  filter_upwards [hall] with k hk
  exact (mem_parabolicPointUnramifiedIntertwiningRegion r r' hLevi hn hQ hv B R _).mpr
    (fun α hα h1 h2 => hk α ⟨hα, h1, h2⟩)

variable [Mono r.data.i.hom.hom.left] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)]

set_option hygiene false in
local notation "B₀" => weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
  r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i

include hLevi hn hn' hQ hv hPpt hUpt hU'pt in
/-- On the opposite chart the twist gives arbitrary decay in the logarithmic
height of the Levi projection. The exponent of the auxiliary power may depend on `χ`. -/
theorem strict_decay (hG : IsConnectedReductive G)
    (h : IsSemidirectDecomposition Ppt M₀ Upt) (hU : IsClosed (Upt : Set (rationalPoints G)))
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (σ : QuotientSpace (U := Upt) U'pt → U'pt) (hσ : ∀ x, Quotient.mk _ (σ x) = x)
    (hbar : ∀ x, ((σ x : U'pt) : rationalPoints G) ∈ parabolicOppositeRadicalPoints r)
    (χ : unramifiedCharacters ν₀)
    (hχ : χ ∈ parabolicPointUnramifiedIntertwiningRegion r B₀ n q v 0) :
    ∀ t : ℝ, ∃ E : ℝ, 0 ≤ E ∧ ∀ x (b : Ppt) (κ : K),
      ((σ x : U'pt) : rationalPoints G) = (b : rationalPoints G) * (κ : rationalPoints G) →
      ‖(χ.val (h.projection b) : ℂ)‖ ≤
        E * (1 + rationalHeight (F := F) ρ (h.projection b : rationalPoints G)) ^ (-t) := by
  let δ := HaarModulus.closedHalfCharacter Upt hU M₀ h.levi_le_normalizer
  have hδ : Continuous δ := Weil.continuous_of_open_kernel _
    (HaarModulus.isOpen_ker_closedHalfCharacter Upt hU M₀ h.levi_le_normalizer)
  have hker : commonNormKernel ν₀ ≤ δ.ker := by
    intro m hm
    have h1 : (parabolicLeviPointHomeomorph r).symm m ∈ rationalCommonNormKernel M := by
      exact (mem_commonNormKernel _ _).mpr (fun i => (mem_commonNormKernel ν₀ m).mp hm i)
    have h2 := rationalCommonNormKernel_le_ker_parabolicLeviHalfModulus r hn hUpt hG h hU h1
    change δ (parabolicLeviPointHomeomorph r ((parabolicLeviPointHomeomorph r).symm m)) = 1 at h2
    rwa [ContinuousMulEquiv.apply_symm_apply] at h2
  let shift : unramifiedCharacters ν₀ := ⟨⟨δ, hδ⟩, hker⟩
  obtain ⟨R, hR⟩ := parabolicOppositeCharacterDecay_of_statements r r' hLevi hn hn' hQ hv
    hUpt hU'pt relativeRootSystem centralSplitTorusCharacter hG h hU K hK ρ hρ 1
  obtain ⟨k, hk, hreg⟩ := ((eventually_gt_atTop 0).and
    (eventually_region r r' hLevi hn hQ hv B₀ χ shift⁻¹ hχ R)).exists
  obtain ⟨T, hT, D, hD⟩ := hR σ hσ hbar _ hreg
  obtain ⟨c, hc, hproj⟩ := exists_rationalMatrixNorm_projection_le r hn hPpt hUpt h K hK ρ hρ
  intro t
  obtain ⟨E, hE, hbound⟩ := log_decay hk (show (0:ℝ) < max 1 (D * c) from lt_max_of_lt_left zero_lt_one) t
  refine ⟨E, hE, fun x b κ he => ?_⟩
  let m := h.projection b
  let X := rationalMatrixNorm F ρ ((σ x : U'pt) : rationalPoints G)
  have hX : 0 < X := zero_lt_one.trans_le (one_le_rationalMatrixNorm F ρ _)
  have hd : ‖(δ m : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
  have hval : ((χ ^ k * shift⁻¹).val m : ℂˣ) = χ.val m ^ k * (δ m)⁻¹ := by
    change (χ.val ^ k * shift.val⁻¹) m = _
    rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
    rfl
  have h1 := hD _ (mem_of_mem_nhds hT) x b κ he
  change ‖(δ m : ℂ)‖ * (‖((χ ^ k * shift⁻¹).val m : ℂ)‖ * 1) ≤ D * X ^ (-(1 : ℝ)) at h1
  rw [hval, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    mul_one, norm_mul, norm_pow, norm_inv, mul_left_comm, mul_inv_cancel₀ hd, mul_one,
    Real.rpow_neg hX.le, Real.rpow_one] at h1
  refine hbound _ _ (norm_pos_iff.mpr (Units.ne_zero _)) (one_le_rationalMatrixNorm F ρ _) ?_
  calc
    _ ≤ (D * X⁻¹) * (c * X) := mul_le_mul h1 (hproj _ b κ he)
      (zero_le_one.trans (one_le_rationalMatrixNorm F ρ _)) ((pow_nonneg (norm_nonneg _) _).trans h1)
    _ = D * c := by field_simp
    _ ≤ _ := le_max_right _ _

end Character

end TemperedIntegral

open TemperedIntegral

set_option backward.isDefEq.respectTransparency.types false in
/-- Waldspurger IV.2.1. Every strictly positive twist on the separating
roots gives an everywhere-defined standard intertwining integral. -/
theorem temperedIntertwining : TemperedIntertwiningStatement.{u, uV} := by
  intro F _ _ _ _ G hG A M P P' Q U U' V _ _ p l p' l' a n n' q v r r' hLevi hn hn' hQ hv
    _ B C Ppt P'pt Mpt Upt U'pt h hU h' hU' K hK hKv hPK s N _ ρ hρ e ν hM
    _ _ _ _ _ _ qν muU' muI _ _ _ _ _ _ hqν π hadm _ ht χ hχ W
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  have : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
    let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := r.isCompatible.levi.isClosedSubgroup.mono
    let := r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ l ≫ p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
  have hsq := parabolic_squaredModulusCompatibility_of_structural r r' relativeRootSystem
    centralSplitTorusCharacter hG hLevi hn hn' h hU h' hU'
  suffices hfull : domain h hU U'pt W qν = ⊤ from
    ⟨hsq, hfull, fullSourceIntertwiner_spec h hU h' hU' W qν muU' muI hqν hM hsq hfull⟩
  rw [← scalarDomain_eq_domain h hU U'pt W qν h' hU' muU' muI hqν hM
    ((SmoothRep.isAdmissible_twist_iff _ _ π).mpr hadm) hsq]
  apply (scalarDomain_eq_top_iff_integrable_at_one h hU U'pt W qν).mpr
  intro f ℓ
  obtain ⟨t, ht0⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  have hc := parabolic_isOpenCellContraction r r' hLevi hn hn' rfl rfl rfl h' t ht0
  rw [← opposite_radical r hG] at hc
  let j := temperedOppositeIndex hG r
  let σ : QuotientSpace (U := Upt) U'pt → U'pt := fun x => (hc.quotientChart.symm x : U'pt)
  have hσ : ∀ x, Quotient.mk _ (σ x) = x := fun x => hc.quotientChart.apply_symm_apply x
  have hbar : ∀ x, ((σ x : U'pt) : rationalPoints G) ∈ parabolicOppositeRadicalPoints r :=
    fun x => (opposite_radical r hG).le (hc.quotientChart.symm x).2
  have hd := strict_decay r r' hLevi hn hn' hQ hv rfl rfl rfl hG h hU K hK ρ hρ
    σ hσ hbar χ hχ
  obtain ⟨d, w, hw, hweight⟩ := exists_weight r hn rfl hG h hU K hK hKv s ρ hρ
  let Ξ (m : Mpt) := s.model.literalXi s.isCompact s.iwasawa (e.symm m)
  have hΞ (m : Mpt) : 0 ≤ Ξ m := by
    let : IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
    let : LocallyOfFiniteType s.model.scheme.X.hom := by
      let := s.model.reductive.smooth
      infer_instance
    exact (rationalXi_pos s.compact.isOpen s.isCompact s.iwasawa
      (s.model.pointHomeomorph.symm (e.symm m))).le
  let τ (m : Mpt) := rationalHeight (F := F) ρ (m : rationalPoints G)
  obtain ⟨D, hD, hb⟩ := scalar_bound h hU K hK π χ.val.toMonoidHom
    (unramifiedCharacter_isOpen_ker ν χ) Ξ τ hΞ (fun m => rationalHeight_nonneg ρ m)
    ht σ hσ hd d f ℓ
  have hcover : ∀ z : radical j, ∃ L : OpenSubgroup (radical j),
      IsCompact (L : Set (radical j)) ∧ z ∈ L := by
    dsimp only [j]
    rw [opposite_radical r hG]
    intro z
    obtain ⟨L, hL, hz⟩ := BruhatTits.DynamicUnipotentContainment.exists_compactOpenSubgroup
      (Dynamic.inverseCocharacter (CommGroupScheme.groupHom r.splitComponentCocharacter ≫
        a ≫ l ≫ p)) {z} isCompact_singleton
    exact ⟨L, hL, hz (Set.mem_singleton z)⟩
  have : qν.Regular := hqν.regular
  refine integrable_chart hc (isClosed_radical j) hU' hcover K hK qν hqν.right_invariant
    ((integrand_isLocallyConstant h hU U'pt W 1 f).comp ℓ.val).continuous (hw.const_mul D) ?_
  intro x k hk
  let u := intersectionSourceHom (radical j) U'pt x
  obtain ⟨b, κ, he⟩ := hPK u
  have hx : ((σ (hc.quotientChart x) : U'pt) : rationalPoints G) =
      (b : rationalPoints G) * (κ : rationalPoints G) := by
    dsimp only [σ]
    rw [Homeomorph.symm_apply_apply]
    exact he
  let κ' : K := ⟨(κ : rationalPoints G) * (k : rationalPoints G), K.mul_mem κ.2 hk⟩
  have he' : ((u * k : radical j) : rationalPoints G) =
      (b : rationalPoints G) * (κ' : rationalPoints G) := by
    change (u : rationalPoints G) * (k : rationalPoints G) =
      (b : rationalPoints G) * ((κ : rationalPoints G) * (k : rationalPoints G))
    rw [he, mul_assoc]
  exact (hb (hc.quotientChart x) b κ hx).trans
    (mul_le_mul_of_nonneg_left (hweight (u * k) b κ' he') hD)

end Langlands.Plancherel
