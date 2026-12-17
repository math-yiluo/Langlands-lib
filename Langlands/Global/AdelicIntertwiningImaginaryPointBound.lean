import Langlands.Global.AdelicIntertwiningImaginaryLineBound
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Global.AdelicIntertwiningParameterShift

/-! # Pointwise bounds for intertwining operators on imaginary lines -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ComplexConjugate
set_option autoImplicit false

namespace Langlands.Global

open Langlands.Analysis.Meromorphic
open GroupScheme AdelicGroupPoints

set_option maxHeartbeats 1200000 in
/-- A scalar evaluation is bounded on each level of a finite Gram form whose
only zero is the origin. The coefficient space may be zero-dimensional. -/
theorem exists_bound_on_gram_level {m : ℕ} (H : Fin m → Fin m → ℂ)
    (hH : ∀ c : Fin m → ℂ, (∑ i, ∑ j, c i * conj (c j) * H i j) = 0 → c = 0)
    (p : Fin m → ℂ) (s : ℂ) :
    ∃ B : ℝ, ∀ c : Fin m → ℂ, (∑ i, ∑ j, c i * conj (c j) * H i j) = s →
      ‖∑ i, c i * p i‖ ≤ B := by
  let q (c : Fin m → ℂ) := ∑ i, ∑ j, c i * conj (c j) * H i j
  let f (c : Fin m → ℂ) := ∑ i, c i * p i
  have hq : Continuous q := by unfold q; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  let S := Metric.sphere (0 : Fin m → ℂ) 1
  have hne (c) (hc : c ∈ S) : ‖q c‖ ≠ 0 := by
    intro h
    have hc0 := hH c (norm_eq_zero.mp h)
    simp [S, hc0] at hc
  have hcont : ContinuousOn (fun c => ‖f c‖ ^ 2 / ‖q c‖) S :=
    (hf.norm.pow 2).continuousOn.div hq.norm.continuousOn hne
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).bddAbove_image hcont
  refine ⟨Real.sqrt (C * ‖s‖), fun c hc => ?_⟩
  change q c = s at hc
  change ‖f c‖ ≤ _
  by_cases h : c = 0
  · simpa [f, h] using Real.sqrt_nonneg (C * ‖s‖)
  let z : ℂ := (‖c‖ : ℂ)⁻¹
  have hz : z ≠ 0 := by simp [z, h]
  have hu : z • c ∈ S := by
    unfold S
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    simp [z, h]
  have hbound : ‖f (z • c)‖ ^ 2 / ‖q (z • c)‖ ≤ C := hC ⟨_, hu, rfl⟩
  have he := (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (hne _ hu).symm)).mp hbound
  have heq : q (z • c) = (z * conj z) * q c := by
    simp only [q, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hef : f (z • c) = z * f c := by simp [f, Finset.mul_sum, mul_assoc]
  rw [heq, hc, hef, norm_mul, mul_pow, norm_mul, norm_mul, RCLike.norm_conj] at he
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hz) 2)
  exact he.trans_eq (by ring)

/-- Every fixed evaluation of the expansion is uniformly bounded as the imaginary
parameter varies in the coefficient domain. -/
def HasImaginaryExpansionPointBound (F : Type) [Field F] [NumberField F]
    (P : GroupScheme (Spec (CommRingCat.of F))) {Y : Type*} {m : ℕ}
    (ψ : Fin m → Y → ℂ) (b : Fin m → ComplexCharacterParameter F P → ℂ)
    (D : Set (ComplexCharacterParameter F P)) : Prop :=
  ∀ g : Y, ∃ B : ℝ, ∀ x : RealCharacterParameter F P, imaginaryParameter F P x ∈ D →
    ‖∑ i, b i (imaginaryParameter F P x) * ψ i g‖ ≤ B

namespace StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  (I J : StandardIndex F G fam.i fam.ν)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [Fintype (relativeWeylGroup fam.i)] in
private theorem mono_family_f_point (L : StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  (fam.rootPresentation L).mono_groupHom_f
attribute [local instance] mono_family_f_point

local notation "P" => fam.P I
local notation "Q" => fam.P J
local notation "R" => fam.rootPresentation I
local notation "A" => AdelicGroupPoints F G

variable {K : Subgroup (AdelicGroupPoints F G)} (hI : IsIwasawaCompact (fam.p I) K)
  (hJ : IsIwasawaCompact (fam.p J) K)
  (π' : fam.P J ⟶ fam.M J) (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  (c : fam.M J ⟶ fam.M I) (hπ' : fam.l J ≫ π' = 𝟙 (fam.M J))
  (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hs)
  (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)

local notation "op" => hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) c π' w
local notation "SqI" => IsSquareIntegrableInducedForm K hI.isCompact rho hs hcalc (fam.p I) (fam.iU I) (fam.l I)
local notation "SqJ" => IsSquareIntegrableInducedForm K hJ.isCompact rho hs hcalc (fam.p J) (fam.iU J) (fam.l J)

include hπ' hw hmax hrho in
set_option maxHeartbeats 3200000 in
/-- The imaginary isometry bounds all point evaluations of a meromorphic
expansion in a fixed independent family of square-integrable forms. -/
theorem hasImaginaryExpansionPointBound_of_independent
    {φ₀ : A → ℂ} (hφ₀ : SqI φ₀)
    {m : ℕ} {ψ : Fin m → A → ℂ} (hψ : ∀ i, SqJ (ψ i))
    (hli : LinearIndependent ℂ ψ)
    {b : Fin m → ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)}
    (hb : ∀ i, IsMeromorphicInCoordinatesOn (b i) D)
    (hexp : ∃ a : ℝ, ∀ lam, (R).IsRegularParameter (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 a lam → ∀ g,
      op φ₀ lam g = ∑ i, b i lam * ψ i g) :
    HasImaginaryExpansionPointBound F P ψ b D := by
  intro g
  have hG := fam.connectedReductive
  have hU := fam.isUnipotentRadical I
  have hV := fam.isUnipotentRadical J
  obtain ⟨π, hπ⟩ := leviProjectionExistence F G P (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hU
  obtain ⟨μI, hμI, hcompI⟩ := wavePacketIwasawaCompatibleMeasureExistence F G P (fam.M I)
    (fam.U I) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hU K hI hmax
  obtain ⟨μJ, hμJ, hcompJ⟩ := wavePacketIwasawaCompatibleMeasureExistence F G Q (fam.M J)
    (fam.U J) (fam.A J) (fam.p J) (fam.iU J) (fam.l J) (fam.a J) (fam.rootPresentation J)
    (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hV K hJ hmax
  obtain ⟨T, hT'⟩ := hw.exists_realWeylParameter_linearEquiv (fam.isCompatible I).levi
    (fam.isCompatible J).levi hπ hπ'
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := EisensteinLine.finiteDimensional_parameters R hG
  let : FiniteDimensional ℝ (RealCharacterParameter F P) :=
    ImaginaryAxis.finiteDimensional_real (X := rationalCharacters P)
  let n := Module.finrank ℝ (RealCharacterParameter F P)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P := (Module.finBasis ℝ _).equivFun.symm
  let e' := e.trans T
  have he (x : Fin n → ℝ) : e' x = realWeylParameter (fam.l I) c π' (e x) :=
    DFunLike.congr_fun hT' (e x)
  obtain ⟨β, hβ, hbcs, hb1⟩ := BoundedWavePacket.exists_weight n
  let s := inducedInnerProduct K hI.isCompact (fam.p I) (fam.l I) μI e β φ₀ φ₀
  let M (i j : Fin m) := inducedInnerProduct K hJ.isCompact (fam.p J) (fam.l J)
    μJ e' β (ψ i) (ψ j)
  have hM (u : Fin m → ℂ) (hu : (∑ i, ∑ j, u i * conj (u j) * M i j) = 0) : u = 0 := by
    have hzero := (inducedInnerProductGram F G Q (fam.M J) (fam.U J)
      (fam.p J) (fam.iU J) (fam.l J) hG (fam.isCompatible J).parabolic hV
      (fam.isCompatible J).levi (fam.isIso_subgroupMultiplication_levi_radical J)
      K hJ rho hs hcalc μJ e' β hβ hbcs hb1 m ψ hψ u).2.mp hu
    exact funext ((Fintype.linearIndependent_iff.mp hli) u hzero)
  obtain ⟨B, hB⟩ := exists_bound_on_gram_level M hM (fun i => ψ i g) s
  refine ⟨B, fun x hx => hB (fun i => b i (imaginaryParameter F P x)) ?_⟩
  exact intertwiningImaginaryIsometry F G P (fam.M I) (fam.U I) Q (fam.M J) (fam.U J)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 (fam.p J) (fam.iU J)
    (fam.l J) π' w c hG hU (fam.isCompatible J).parabolic hV (fam.isCompatible J).levi
    (fam.isIso_subgroupMultiplication_levi_radical J) hπ' hw K hI hJ rho hs hcalc hmax hrho
    μI μJ hcompI hcompJ e e' he β β hβ hbcs hb1 hβ hbcs hb1 1 m (fun _ => φ₀)
    (fun _ => ψ) (fun _ => b) D (fun _ => hφ₀) (fun _ => hψ) (fun _ => hb) (fun _ => hexp)
    (fun _ => b) D (fun _ => hb) (fun _ _ _ _ => rfl) x 0 0 hx

include hπ' hw hmax hrho in
set_option maxHeartbeats 3200000 in
/-- Reducing to an independent subfamily keeps the coefficient domain and
therefore gives the point bound for an arbitrary finite expansion. -/
theorem hasImaginaryExpansionPointBound
    {φ₀ : A → ℂ} (hφ₀ : SqI φ₀)
    {m : ℕ} {ψ : Fin m → A → ℂ} (hψ : ∀ i, SqJ (ψ i))
    {b : Fin m → ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)}
    (hb : ∀ i, IsMeromorphicInCoordinatesOn (b i) D)
    (hexp : ∃ a : ℝ, ∀ lam, (R).IsRegularParameter (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 a lam → ∀ g,
      op φ₀ lam g = ∑ i, b i lam * ψ i g) :
    HasImaginaryExpansionPointBound F P ψ b D := by
  obtain ⟨k, σ, hli, hA⟩ := exists_fin_linearIndependent_subfamily ψ
  choose a ha using hA
  let u := ψ ∘ σ
  let f (i : Fin k) (lam : ComplexCharacterParameter F P) := ∑ j, b j lam * a j i
  have hf (i) : IsMeromorphicInCoordinatesOn (f i) D := by
    let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hb (σ i)).1
    have hD := (hb (σ i)).isOpenDenseInCoordinates
    exact isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun j _ => (hb j).mul_const' hD (a j i)
  have heq (lam) (g) : ∑ i, b i lam * ψ i g = ∑ i, f i lam * u i g :=
    sum_mul_eq_sum_of_expansion ψ u a ha (fun i => b i lam) g
  obtain ⟨t, ht⟩ := hexp
  intro g
  obtain ⟨B, hB⟩ := fam.hasImaginaryExpansionPointBound_of_independent I J hI hJ π' w c
    hπ' hw rho hs hcalc hmax hrho hφ₀ (fun i => hψ (σ i)) hli hf
    ⟨t, fun lam hl x => (ht lam hl x).trans (heq lam x)⟩ g
  exact ⟨B, fun x hx => by rw [heq]; exact hB x hx⟩

include hπ' hw hmax hrho in
set_option maxHeartbeats 4200000 in
/-- On a transverse line mapping the imaginary axis to imaginary parameters,
every fixed output value has a bounded holomorphic trace on that axis. A fixed
imaginary twist of the square-integrable source is allowed. -/
theorem hasBoundedImaginaryContinuation_intertwiningOperator
    {φ₀ φ : A → ℂ} (hφ₀ : SqI φ₀)
    (hφ : IsAutomorphicFunctionOn F G hs hcalc
      (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I))
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (y : RealCharacterParameter F P)
    (htw : ∀ g, φ g = φ₀ g * hI.heightPower (imaginaryParameter F P y) g)
    (v : ComplexCharacterParameter F P)
    (hv : IsTransverseRegularParameterLine R
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      fam.maximalSplit.isSplitSubtorus.1 v)
    (him : ∀ z : ℂ, z.re = 0 → z • v ∈ Set.range (imaginaryParameter F P)) (g : A) :
    HasBoundedImaginaryContinuation (fun z : ℂ => op φ (z • v) g) := by
  have hG := fam.connectedReductive
  have hU := fam.isUnipotentRadical I
  have hV := fam.isUnipotentRadical J
  have hm := fam.isIso_subgroupMultiplication_levi_radical J
  have hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  have hT := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨m, ψ, b, D, hψ, hD, hb, a, ha⟩ :=
    MainTermFamily.intertwiningSquareIntegrableExpansion F G P (fam.M I) (fam.U I) Q
      (fam.M J) (fam.U J) (fam.A I) (fam.A J) (fam.p I) (fam.iU I) (fam.l I)
      (fam.a I) R hA hT (fam.p J) (fam.iU J) (fam.l J) (fam.a J)
      (fam.rootPresentation J) π' w c hG hU hV hm hπ' hw K hI hJ rho hs hcalc φ₀ hmax hrho hφ₀
  obtain ⟨B, hB⟩ := fam.hasImaginaryExpansionPointBound I J hI hJ π' w c hπ' hw
    rho hs hcalc hmax hrho hφ₀ hψ hb ⟨a, ha⟩ g
  let shift := imaginaryParameter F P y
  let α := hJ.heightPower (weylParameter (fam.l I) c π' shift) g
  let H (lam : ComplexCharacterParameter F P) := ∑ i, b i lam * ψ i g
  have he (lam) (hlam : (R).IsRegularParameter hA hT a lam) :
      H (lam + shift) * α = op φ lam g := by
    have hl := (EisensteinLine.isRegularParameter_add_imaginaryParameter R hA hT lam y).mpr hlam
    have heq : hI.parameterTwist φ₀ (lam + shift) = hI.parameterTwist φ lam := by
      funext x
      simp only [IsIwasawaCompact.parameterTwist, htw, shift, IsIwasawaCompact.heightPower,
        map_add, LinearMap.add_apply, Complex.exp_add]
      ring
    unfold H
    rw [← ha _ hl]
    unfold IsIwasawaCompact.intertwiningOperator
    rw [map_add, neg_add, hJ.heightPower_add']
    have hint : hI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ fam.p J) w φ₀ (lam + shift) g =
        hI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ fam.p J) w φ lam g := by
      simp only [IsIwasawaCompact.intertwiningIntegral, IsIwasawaCompact.intertwiningIntegrand, heq]
    rw [hint, mul_right_comm _ _ α, mul_assoc _ _ α,
      show hJ.heightPower (-weylParameter (fam.l I) c π' shift) g * α = 1 from
        hJ.heightPower_neg_mul_self _ _, mul_one]
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := EisensteinLine.finiteDimensional_parameters R hG
  obtain ⟨E, hH, hDE⟩ : ∃ E, IsMeromorphicInCoordinatesOn H E ∧ D ⊆ E := by
    rcases isEmpty_or_nonempty (Fin m) with hempty | hne
    · refine ⟨univ, ?_, subset_univ _⟩
      simpa [H] using (isMeromorphicInCoordinatesOn_const (X := ComplexCharacterParameter F P) (0 : ℂ))
    have ho := (hb (Classical.choice hne)).isOpenDenseInCoordinates
    exact ⟨D, isMeromorphicInCoordinatesOn_sum' Finset.univ (h := fun j lam => b j lam * ψ j g)
      ho (fun j _ => (hb j).mul_const' ho (ψ j g)), Subset.rfl⟩
  have hH' := (hH.mul_const' hH.isOpenDenseInCoordinates α).comp_add_const shift
  obtain ⟨s, M, hM, heq, hval⟩ := intertwiningOperator_lineTrace R hA hT
    (fam.p J) (fam.iU J) (fam.l J) π' w c hG hU (fam.isCompatible J).parabolic hV
    (fam.isCompatible J).levi hm hπ' hw hI hJ rho hs hcalc φ hmax hrho hφ v hv g hH' a he
  refine ⟨s, B * ‖α‖, M, hM, heq, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := him z hz
  have hsum : imaginaryParameter F P (x + y) = z • v + shift := by rw [map_add, hx]
  have hd : z • v + shift ∈ D := hD ⟨x + y, hsum⟩
  obtain ⟨han, hv'⟩ := hval z (hDE hd)
  refine ⟨han, ?_⟩
  rw [hv', norm_mul, ← hsum]
  exact mul_le_mul_of_nonneg_right (hB _ (hD ⟨_, rfl⟩)) (norm_nonneg _)

end StandardParabolicFamily
end Langlands.Global
