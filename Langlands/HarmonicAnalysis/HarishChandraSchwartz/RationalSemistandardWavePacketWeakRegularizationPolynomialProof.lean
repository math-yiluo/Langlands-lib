import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeIwasawaWeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDominationReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPolynomialXi

/-! # Integrability of the regularized weak integrand on `U' × O` -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 4400000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

set_option hygiene false in
local notation "modulus" r:arg z:arg => ((Jacquet.dynamicParabolicModulus
  (Dynamic.inverseCocharacter (r).hom)
  ⟨(z : rationalPoints G), levi_le_oppositeDynamicLevi r (z).2⟩ : ℝ≥0) : ℝ)

section Height

variable {K : OpenSubgroup (rationalPoints G)}
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

set_option hygiene false in
local notation "σ" => rationalHeight (F := F) ρ

private theorem exists_log_height_bound_of_factorization
    (q : SemistandardSpectralIndex i) (r : CocharacterPresentation hG q)
    (hFactor : OppositeIwasawaFactorization r K)
    (hcomparison : ∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (u : radical q) (z : levi q) (n k : rationalPoints G),
        n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
          (Dynamic.inverseCocharacter r.hom) →
        k ∈ K → (z : rationalPoints G) * n * k = u →
        C₁ * (1 + σ u) ≤ C₀ - Real.log (modulus r z) ∧
        C₀ - Real.log (modulus r z) ≤ C₂ * (1 + σ z) ∧
        C₂ * (1 + σ z) ≤ C₃ * (1 + σ u)) :
    ∃ C B : ℝ, 0 < B ∧ ∀ u : radical q,
      B * σ (oppositeIwasawaLevi r K hFactor (u : rationalPoints G) : rationalPoints G) ≤
        C - Real.log (oppositeIwasawaModulus r K hFactor (u : rationalPoints G)) := by
  obtain ⟨C₀, C₁, C₂, C₃, h₁, h₂, h₃, hcomp⟩ := hcomparison
  refine ⟨C₀, C₁ * C₂ / C₃, div_pos (mul_pos h₁ h₂) h₃, fun u => ?_⟩
  let z := oppositeIwasawaLevi r K hFactor (u : rationalPoints G)
  let n := (oppositeIwasawaCoordinates r K hFactor (u : rationalPoints G)).2
  let k := oppositeIwasawaCompact r K hFactor (u : rationalPoints G)
  have hδ : modulus r z = oppositeIwasawaModulus r K hFactor (u : rationalPoints G) := rfl
  obtain ⟨hlow, _, hupp⟩ :=
    hcomp u z n k n.2 (oppositeIwasawaCompact_mem r K hFactor u) (oppositeIwasawa_eq r K hFactor u).symm
  rw [hδ] at hlow
  change (C₁ * C₂ / C₃) * σ z ≤ C₀ - Real.log (oppositeIwasawaModulus r K hFactor u)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ h₃).mpr
  calc
    C₁ * C₂ * σ z ≤ C₁ * (C₂ * (1 + σ z)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h₂.le) h₁.le
    _ ≤ C₁ * (C₃ * (1 + σ u)) := mul_le_mul_of_nonneg_left hupp h₁.le
    _ = (C₁ * (1 + σ u)) * C₃ := by ring
    _ ≤ (C₀ - Real.log (oppositeIwasawaModulus r K hFactor u)) * C₃ :=
      mul_le_mul_of_nonneg_right hlow h₃.le

end Height

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (chosenLeviModel t.1) (d t.1)
  (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))

variable {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- The opposite weak-term integrand with positive modulus damping is integrable on the
product of the radical and the unitary orbit. -/
theorem commonLeviRegularizedWeakIntegrability :
    CommonLeviRegularizedWeakIntegrabilityStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hKv hSource hHaar hSchwartz τ hτ t q _ hFactor v m ε hε
  let r := C.presentation q
  let s := semistandardLeviCompactTrace hi ν hG hν K hKv q
  let Ξ := s.model.literalXi s.isCompact s.iwasawa
  let σ := rationalHeight (F := F) ρ
  let δ := oppositeIwasawaModulus r K hFactor
  let z := oppositeIwasawaLevi r K hFactor
  let dens := GlobalForm.componentDensity hG a ha mu C.presentation Q t
  let μU := subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)
  let μO := GlobalSynthesis.componentOrbitMeasure a ha mu hindex t
  have hXi (x : levi q) : 0 ≤ Ξ x := by
    let : IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
    let : LocallyOfFiniteType s.model.scheme.X.hom := by
      let := s.model.reductive.smooth
      infer_instance
    exact (rationalXi_pos s.compact.isOpen s.isCompact s.iwasawa (s.model.pointHomeomorph.symm x)).le
  have hσ (x : levi q) : 1 ≤ 1 + σ x := by linarith [rationalHeight_nonneg ρ (x : rationalPoints G)]
  obtain ⟨b, hb⟩ := exists_norm_componentDensity_le C Q t
  have hweak (Y : Sections t) : ∃ B > 0, ∃ d : ℕ,
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
        ‖dens ω * oppositeWeakConstantTerm r τ (C.componentCoefficient t Y ω) x‖ ≤
          B * Ξ x * (1 + σ x) ^ d := by
    obtain ⟨B, hB, d, hBound⟩ := exists_norm_oppositeWeakConstantTerm_le_polynomialXi C hi hν hK hPK
      ρ hρ τ hτ t q s (hSource.2.1 t.1) Y
    refine ⟨(|b| + 1) * B, by positivity, d, fun ω x => ?_⟩
    rw [norm_mul]
    calc
      _ ≤ (|b| + 1) * (B * Ξ x * (1 + σ x) ^ d) := mul_le_mul
        ((hb ω).trans (by linarith [le_abs_self b])) (hBound ω x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨B, hB, p, hB'⟩ := exists_uniform_polynomial_bound_of_finite (finite_translates t v hK)
    (fun Y ω x => ‖dens ω * oppositeWeakConstantTerm r τ (C.componentCoefficient t Y ω) x‖)
    hXi hσ hweak
  have hMeas := aestronglyMeasurable_weakTerm C hindex Q τ t q v m
    (fun Y => oppositeWeakConstantTermIntegrability C hindex Q hK hPK ρ hi hν hρ hKv hSource
      hHaar hSchwartz τ hτ t q Y m) μU
  have hδloc : IsLocallyConstant δ := RationalDynamicSource.isLocallyConstant_iwasawaModulus
    (Dynamic.inverseCocharacter r.hom) K hK hFactor
  have hδcont : Continuous fun u : radical q => ((δ (u : rationalPoints G) ^ ε : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp
      ((hδloc.continuous.comp continuous_subtype_val).rpow_const fun u => Or.inl ?_)
    exact (oppositeIwasawaModulus_pos r K hFactor u).ne'
  have hRegMeas : AEStronglyMeasurable (fun uv : radical q × GlobalForm.OrbitPoint a ha mu t =>
      ((δ (uv.1 : rationalPoints G) ^ ε : ℝ) : ℂ)) (μU.prod μO) :=
    hδcont.aestronglyMeasurable.comp_fst
  obtain ⟨e, he⟩ := oppositeIwasawaLeviWeightIntegrability hG ν hK ρ hi hν hρ hKv q r s
  obtain ⟨w, hw, hwb⟩ := he m
  obtain ⟨A, D, hD, hLog⟩ := exists_log_height_bound_of_factorization ρ q r hFactor
    (oppositeIwasawa_modulusHeightComparison hi hν hρ hKv r)
  obtain ⟨E, hE, hEb⟩ := exists_exp_neg_le_rpow (mul_pos hε hD) (e + (p : ℝ))
  let M := Real.exp (ε * (A + D * σ m)) * E
  have hM : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) hE
  refine Integrable.mono' ((hw.const_mul (B * M)).mul_prod (integrable_const (1 : ℝ)))
    (hRegMeas.mul hMeas) (ae_of_all _ ?_)
  rintro ⟨u, ω⟩
  let x := m * z u
  let k := oppositeIwasawaCompact r K hFactor (u : rationalPoints G)
  let P := 1 + σ x
  let δu := δ (u : rationalPoints G)
  have hP : 0 < P := zero_lt_one.trans_le (hσ x)
  have hδu : 0 < δu := oppositeIwasawaModulus_pos r K hFactor u
  have hLog' : D * σ x ≤ A + D * σ m - Real.log δu := by
    have ht := rationalHeight_mul_le ρ (m : rationalPoints G) (z u : rationalPoints G)
    have hb' : D * σ x ≤ D * (σ m + σ (z u)) := mul_le_mul_of_nonneg_left ht hD.le
    linarith [hLog u]
  have hDamp : δu ^ ε ≤ M * P ^ (-(e + (p : ℝ))) := by
    have h := mul_le_mul_of_nonneg_right hLog' hε.le
    have h' : Real.log δu * ε ≤ ε * (A + D * σ m) + -(ε * D * σ x) := by linarith
    calc
      δu ^ ε = Real.exp (Real.log δu * ε) := Real.rpow_def_of_pos hδu _
      _ ≤ Real.exp (ε * (A + D * σ m) + -(ε * D * σ x)) := Real.exp_le_exp.mpr h'
      _ = _ := Real.exp_add _ _
      _ ≤ Real.exp (ε * (A + D * σ m)) * (E * P ^ (-(e + (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hEb _ (rationalHeight_nonneg ρ (x : rationalPoints G)))
          (Real.exp_nonneg _)
      _ = _ := by dsimp only [M]; ring
  have hk := oppositeIwasawaCompact_mem r K hFactor u
  have hBv := hB' ((act t) (k, 1) v) ⟨k, hk, rfl⟩ ω x
  let coords := oppositeIwasawaCoordinates r K hFactor (u : rationalPoints G)
  have hz : (⟨(z u : rationalPoints G), levi_le_oppositeDynamicLevi r (z u).2⟩ :
      Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom)) = coords.1 := Subtype.ext rfl
  have hW : Real.sqrt δu * Ξ x * P ^ (-e) ≤ w u := by
    have h := hwb u (z u) (coords.2 : rationalPoints G) k coords.2.2 hk
      (oppositeIwasawa_eq r K hFactor u).symm
    rw [hz, dynamicHalfModulus_oppositeIwasawa, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h
  have hEq := oppositeWeakConstantTerm_mul_eq_iwasawa C τ hτ t q hFactor v m ω (u : rationalPoints G)
  rw [dynamicHalfModulus_oppositeIwasawa] at hEq
  have hEq' : commonLeviWeakTerm C τ t q v m ω u = _ := hEq
  have hPow : P ^ (-(e + (p : ℝ))) * P ^ p = P ^ (-e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hP]
    ring_nf
  rw [commonLeviRegularizedWeakIntegrand]
  dsimp only
  rw [hEq', mul_left_comm (dens ω), norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hδu.le _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change δu ^ ε * (Real.sqrt δu * ‖dens ω *
      oppositeWeakConstantTerm r τ (C.componentCoefficient t ((act t) (k, 1) v) ω) x‖) ≤
    (B * M * w u) * 1
  calc
    _ ≤ δu ^ ε * (Real.sqrt δu * (B * Ξ x * P ^ p)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hBv (Real.sqrt_nonneg _)) (Real.rpow_nonneg hδu.le _)
    _ ≤ (M * P ^ (-(e + (p : ℝ)))) * (Real.sqrt δu * (B * Ξ x * P ^ p)) :=
      mul_le_mul_of_nonneg_right hDamp (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hB.le (hXi x)) (pow_nonneg hP.le _)))
    _ = B * M * (Real.sqrt δu * Ξ x * P ^ (-e)) := by rw [← hPow]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (mul_nonneg hB.le hM)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
