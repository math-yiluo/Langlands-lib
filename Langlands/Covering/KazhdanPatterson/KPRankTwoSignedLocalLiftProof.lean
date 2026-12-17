import Langlands.Covering.KazhdanPatterson.KPRankTwoSignedLocalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoMatchedPrincipalProof
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation
import Langlands.Covering.KazhdanPatterson.KPRankTwoJacquetModel
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaProof
import Langlands.JacquetLanglands.CentralCharacterCompatibility
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Smooth.IrreducibleRealization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear (scalar)
open Classification (HasScalarCharacter IsIrreducibleSocle)
attribute [local instance] trivialCoefficientAction
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n]
    {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear 2 F) W}

/-- Rank-two cancellation uses only the torus restriction in this rank. -/
private theorem scalar_root_of_match (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hd : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0))
      (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hi : π.IsIrreducible) (ha : IsAdmissible π) {ω : Fˣ →* ℂˣ} (hw : HasScalarCharacter π scalar ω) :
    let G := K.pointwiseMul (determinantTwist H 0)
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace (GeneralLinear 2 F) := borel _
    haveI : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
      (k : SchwartzBruhat G.Extension) (f : SchwartzBruhat (GeneralLinear 2 F)),
      (∀ a x, k (inl G a * x) = (ε.val a : ℂ)⁻¹ * k x) →
      KPStarOrbitalMatch hn K H 0 f k → Character.distribution μ π ha f ≠ 0 →
      ∀ z : rootsOfUnity n F, ω z = 1 := by
  intro G
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  intro μ _ k φ hk hm hφ z
  let τ := SmoothRep.of π ha.1
  have hl : τ.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible (A := τ) hi
  obtain ⟨θ, hθ, loc⟩ := characterLocalIntegrability F 2 π ha hi
  have hv (x : GeneralLinear 2 F) (hx : IsRegularSemisimple (x ^ n)) (t : GeneralLinear 2 F)
      (ht : t ^ n = x ^ n) : HasCharacterValue π ha t (kpLinearCharacter τ t) := by
    have h := hθ.hasCharacterValue (loc t (rankTwo_regular_of_power (n := n) (by rw [ht]; exact hx)))
    rw [kpLinearCharacter_eq (τ := τ) (hτ := ha) h]
    exact h
  obtain ⟨x, hx, hne⟩ := exists_rankTwo_matched_star_ne_zero hn K H D ε π ha hl
    (kpLinearCharacter τ) hv μ k φ hk hm hφ
  let f (t : GeneralLinear 2 F) := (kpWeylDiscriminantFactor t : ℂ) * kpLinearCharacter τ t *
    (ε.val (kpTwistedStarLiftRatio hn K H 0 x t) : ℂ)
  let g (t : GeneralLinear 2 F) := ∑ᶠ (_ : t ^ n = x ^ n), f t
  have hg : (∑ᶠ t, g t) ≠ 0 := by
    intro he
    apply hne
    unfold kpStarCharacterTransform
    change (_ * ∑ᶠ t, g t) / _ = 0
    rw [he, mul_zero, zero_div]
  have hgt (t : GeneralLinear 2 F) : g (scalar z.val * t) = (ω z : ℂ) * g t := by
    have hpow : (scalar z.val * t) ^ n = t ^ n := by
      have hcom : Commute (scalar z.val) t := Matrix.GeneralLinearGroup.scalar_commute _ _
      rw [hcom.mul_pow, ← map_pow, show z.val ^ n = 1 from z.property, map_one, one_mul]
    unfold g
    classical
    rw [hpow, finsum_eq_if, finsum_eq_if]
    split_ifs with ht
    swap
    · exact (mul_zero _).symm
    have hs := kpStar_scalar_root hζ hn hA K H 0 hH hd t (by rw [ht]; exact hx) z
    unfold f kpWeylDiscriminantFactor kpTwistedStarLiftRatio
    rw [hs, BaseChange.weylDiscriminant_scalar_mul, kpLinearCharacter_scalar_mul (τ := τ) hw]
    ring
  have he : (ω z : ℂ) * (∑ᶠ t, g t) = (∑ᶠ t, g t) := by
    rw [mul_finsum]
    exact (finsum_congr fun t => (hgt t).symm).trans (finsum_comp_equiv (f := g) (Equiv.mulLeft (scalar z.val)))
  exact Units.ext (mul_right_cancel₀ hg (he.trans (one_mul _).symm))

omit [CharZero F] in
private theorem exceptional_order {χ : Fin 2 → Fˣ →* ℂˣ} {η : Fˣ →* ℂˣ}
    (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) (hp : IsRankTwoExceptionalPair χ η) :
    ∃ ρ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((ρ i).ker : Set Fˣ)) ∧
      IsRankTwoExceptionalPair ρ η ∧ ρ 0 = ρ 1 * kpAbsoluteValueCharacter F ∧
      (ρ = χ ∨ ρ ∘ Fin.rev = χ) := by
  have h : η * rankTwoHalfNorm F = η / rankTwoHalfNorm F * kpAbsoluteValueCharacter F := by
    have aux {A : Type} [CommGroup A] (a b : A) : a * b = a / b * b ^ 2 := by
      rw [sq, ← _root_.mul_assoc, div_mul_cancel]
    rw [← rankTwoHalfNorm_sq]
    exact aux η _
  rcases hp with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact ⟨χ, ho, Or.inl ⟨h₀, h₁⟩, by rw [h₀, h₁, h], Or.inl rfl⟩
  · refine ⟨χ ∘ Fin.rev, fun i => ho _, Or.inl ⟨h₁, h₀⟩, ?_, Or.inr ?_⟩
    · change χ 1 = χ 0 * _
      rw [h₁, h₀, h]
    · funext i
      fin_cases i <;> rfl

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem socle_equiv {U V : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ (GeneralLinear 2 F) V} {σ : Representation ℂ (GeneralLinear 2 F) U}
    (hi : π.IsIrreducible) (h : IsIrreducibleSocle ρ σ) (j : π.IntertwiningMap ρ)
    (hj : Function.Injective j) : Nonempty (π.Equiv σ) := by
  obtain ⟨e⟩ := h.nonempty_socleEquiv
  exact ⟨(Classification.socleEquivOfInjective j hj (h.socle_eq π hi j hj)).trans e.symm⟩

/-- Nonvanishing detects a lift up to the sign of an exceptional quotient. -/
theorem kpRankTwoSignedLocalLift : KPRankTwoSignedLocalLiftStatement := by
  intro hmet F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  intro μ _ W _ _ π hi ha h
  obtain ⟨k, f, hk, hm, hf⟩ := h
  have hd := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hK (t u : Fin 2 → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    have hh := hd t u
    rw [rankTwo_zero_twist] at hh
    exact hh
  obtain ⟨ω, hw⟩ := exists_hasScalarCharacter_generalLinear π ha hi
  have hroot := scalar_root_of_match hζ hn hA K H hH hd D ε hi ha hw μ k f hk hm hf
  have hskew := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  obtain ⟨ωt, ⟨hg, hr⟩, _⟩ := rankTwo_centralCharacter_existsUnique hn hA H G hd hskew hrad ε ω hroot
  have hM := (hmet F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε ω ωt hg hr).1
  by_cases hsc : GeneralLinear.IsSupercuspidal π
  · have hess : JacquetLanglands.IsEssentiallySquareIntegrable π :=
      padicSupercuspidalEssentialSquareIntegrability (CharZeroLocalField.residueChar F)
        (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) 2 (by decide) W π hi hsc
    obtain ⟨L, _, hl, _⟩ := hM W π ⟨hi, hess, hw⟩
    exact ⟨L, W, _, _, π, ha, 1, hl, Or.inl rfl, fun _ _ _ _ => (one_mul _).symm⟩
  have hInd := kpCoverInducedCharacterFormula.{0,0}
  have hpr := kpRankTwoMatchedPrincipal F n hn hζ K H hH hK D ε μ
  rcases rankTwo_target_dichotomy hi ha hsc with ⟨χ, ho, hχ, ⟨e⟩⟩ | ⟨χ, ho, hχ, j, hj⟩
  · rw [Character.distribution_eq_of_equiv μ ha (rankTwoLinearPrincipal_admissible χ ho) e] at hf
    have hz := hpr χ ho k f hk hm hf
    obtain ⟨P, _, _, hl⟩ := exists_rankTwo_nonexceptional_lift hn hζ hA H hH hc ψ hψ hInd χ ho hz hχ
      (rankTwoLinearPrincipal_irreducible χ ho hχ) D ε
    exact ⟨P.principalSeries hn, W, _, _, π, ha, 1, hl.of_equiv_right e.symm, Or.inl rfl,
      fun _ _ _ _ => (one_mul _).symm⟩
  obtain ⟨η, hη, hp⟩ := exists_rankTwoExceptionalPair ho hχ
  by_cases hz : ∀ z : rootsOfUnity n F, η z = 1
  · have ht (i : Fin 2) (z : rootsOfUnity n F) : χ i z = 1 := (hp.root i z).trans (hz z)
    obtain ⟨P, rfl⟩ := exists_rankTwoParameter H hd hA hskew hrad ε χ ht D hn ho
    have hE := rankTwoExceptionalTransfer_of_specialTransfer hmet hInd
      (rankTwoSpecialTransfer_of_metaplectic hmet)
    obtain ⟨L, U, _, _, ρ, _, hs, hl, _⟩ := hE F n hζ hn hA H hH hc ψ hψ D ε P η hη hz hp
    obtain ⟨e⟩ := socle_equiv hi hs j hj
    exact ⟨L, W, _, _, π, ha, 1, hl.of_equiv_right e.symm, Or.inl rfl,
      fun _ _ _ _ => (one_mul _).symm⟩
  have hwχ := (rankTwo_scalar_of_embedding hi hw j hj).trans hp.product
  obtain ⟨ρ, hop, hρ, hdesc, hord⟩ := exceptional_order ho hp
  obtain ⟨X, Z, ⟨hX, hZ, i, p, hinj, hsurj, hex⟩, hess⟩ := exists_rankTwoSpecialPair ρ hop hdesc
  have haY := rankTwoLinearPrincipal_admissible ρ hop
  have haX := isAdmissible_of_injective i hinj haY
  obtain ⟨ωX, hωX⟩ := exists_hasScalarCharacter_generalLinear X.representation haX hX.1
  have hω : ωX = ω := (rankTwo_scalar_of_embedding hX.1 hωX i hinj).trans (hρ.product.trans hwχ.symm)
  rw [hω] at hωX
  obtain ⟨L, _, hl, _⟩ := hM X X.representation ⟨hX.1, hess, hωX⟩
  rcases hord with he | he
  · rw [he] at hX
    obtain ⟨e⟩ := socle_equiv hi hX j hj
    exact ⟨L, W, _, _, π, ha, 1, hl.of_equiv_right e.symm, Or.inl rfl,
      fun _ _ _ _ => (one_mul _).symm⟩
  obtain ⟨jZ, hjZ, _⟩ := hZ.2
  have haZ := isAdmissible_of_injective jZ hjZ
    (rankTwoLinearPrincipal_admissible (ρ ∘ Fin.rev) (fun r => hop (Fin.rev r)))
  rw [he] at hZ
  obtain ⟨e⟩ := socle_equiv hi hZ j hj
  let Y := SmoothRep.of (rankTwoLinearPrincipal ρ) haY.1
  have hseq : SmoothRep.IsShortExact (A := X) (B := Y) (C := Z) i p :=
    ⟨hinj, hsurj, Submodule.ext fun v => (hex v).symm⟩
  have hadd := Character.distribution_eq_add_of_isShortExact μ X Y Z haX haY haZ i p hseq
  refine ⟨L, X, _, _, X.representation, haX, -1, hl, Or.inr rfl, ?_⟩
  intro k' f' hk' hm'
  have hzero : Character.distribution μ Y.representation haY f' = 0 := by
    by_contra hne
    have ht := hpr ρ hop k' f' hk' hm' hne
    exact hz fun z => (hρ.root 0 z).symm.trans (ht 0 z)
  rw [hadd, LinearMap.add_apply] at hzero
  rw [Character.distribution_eq_of_equiv μ ha haZ e, neg_one_mul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hzero)

end Langlands.KazhdanPatterson
