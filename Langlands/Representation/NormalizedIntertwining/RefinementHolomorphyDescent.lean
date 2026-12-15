import Langlands.Representation.NormalizedIntertwining.AffineParameterPullback
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.NormalizedIntertwining.RationalFamilyDescent
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof

/-! # Descent of holomorphy through an integral square -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory _root_.Polynomial

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}

local notation "T" => F.canonicalTopologicalData
local notation "π₁" => permutedBlocks σ π
local notation "v₁" => permutedParameter (B := B) σ

set_option maxHeartbeats 1500000 in
private theorem holomorphic_of_chamberNumerator
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    {M : RationalFamily π π₁ id v₁}
    {L : Fin B.length → Fin B.length → ℂ[X]} {ε : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors F ψ ν σ π L ε)
    (hM : IsSelfDualUnnormalizedPresentation F ψ ν σ π M)
    (Q : RationalFamily π ρ id η)
    (D : ∀ t, InducedMap T (permutedShape B σ) π₁ (v₁ t) ρ (η t))
    (Dc : CompactChart T (permutedShape B σ) π₁ →ₗ[ℂ] CompactChart T C ρ)
    (hD : ∀ t, Function.Injective (D t))
    (hDc : ∀ t v, compactRestriction (D t v) = Dc (compactRestriction v))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hUreg : ∀ t ∈ U, M.IsRegularAt t ∧ normalizingNumerator T σ L t ≠ 0)
    (hcomp : ∀ t ∈ U,
      (normalizingNumerator T σ L t * M.denAt t) • Q.num t =
        (Q.denAt t * normalizingDenominator T σ L ε t) • (D t).comp (M.num t))
    {s : Fin B.length → ℂ} (hs : Q.IsRegularAt s) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  let a := normalizingNumerator T σ L
  let b := normalizingDenominator T σ L ε
  have hrange := Q.range_num_le_of_isOpen D Dc hDc hU hne (fun t ht => by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    have hc : a t * M.denAt t ≠ 0 := mul_ne_zero (hUreg t ht).2 (hUreg t ht).1
    have h := congrArg (fun A => A f) (hcomp t ht)
    change (a t * M.denAt t) • Q.num t f = (Q.denAt t * b t) • D t (M.num t f) at h
    refine ⟨(a t * M.denAt t)⁻¹ • ((Q.denAt t * b t) • M.num t f), ?_⟩
    change D t ((a t * M.denAt t)⁻¹ • ((Q.denAt t * b t) • M.num t f)) = Q.num t f
    rw [map_smul, map_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul])
  obtain ⟨P, hden, hnum, _⟩ := Q.exists_imageDescent D Dc hD hDc hrange
  have hdenAt (t : Fin B.length → ℂ) : P.denAt t = Q.denAt t := by
    rw [RationalFamily.denAt, hden]
    rfl
  refine ⟨P, ⟨L, ε, M, hL, hM, ?_⟩, ne_of_eq_of_ne (hdenAt s) hs⟩
  apply P.smul_num_eq_of_isOpen M (fun t => a t * M.denAt t) (fun t => P.denAt t * b t)
    ((analyticOnNhd_normalizingNumerator σ L).mul (analyticOnNhd_regularEval _ _))
    ((analyticOnNhd_regularEval _ _).mul (analyticOnNhd_normalizingDenominator σ L ε)) hU hne
  intro t ht
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply hD t
  have hnum_f : D t (P.num t f) = Q.num t f := congrArg (fun A => A f) (hnum t)
  change D t ((a t * M.denAt t) • P.num t f) =
    D t ((P.denAt t * b t) • M.num t f)
  rw [map_smul, map_smul, hnum_f, hdenAt]
  exact congrArg (fun A => A f) (hcomp t ht)

variable {τ : Equiv.Perm (Fin C.length)} (f : Fin C.length → Fin B.length) (b : Fin C.length → ℂ)
  {u : (Fin B.length → ℂ) → Fin C.length → ℂ}

local notation "ρ₁" => permutedBlocks τ ρ

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Holomorphy on an affine parameter slice descends through a commuting integral square
whose normalizing factors agree. The comparison uses fixed maps on the compact charts. -/
theorem normalizedHolomorphic_of_affineRefinement
    (hu : u = affineExponents f b)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible (π i).representation ∧
      (π i).IsAdmissible)
    (E : ∀ t, InducedMap T B π t ρ (u t))
    (D : ∀ t, InducedMap T (permutedShape B σ) π₁ (v₁ t) ρ₁ (permutedParameter τ (u t)))
    (Ec : CompactChart T B π →ₗ[ℂ] CompactChart T C ρ)
    (Dc : CompactChart T (permutedShape B σ) π₁ →ₗ[ℂ] CompactChart T (permutedShape C τ) ρ₁)
    (hEc : ∀ t x, compactRestriction (E t x) = Ec (compactRestriction x))
    (hD : ∀ t, Function.Injective (D t))
    (hDc : ∀ t x, compactRestriction (D t x) = Dc (compactRestriction x))
    (hchamber : ∀ a b, ∃ c, ∀ t ∈ convergenceChamber σ c,
      t ∈ convergenceChamber σ a ∧ u t ∈ convergenceChamber τ b)
    (hsquare : letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel F.Carrier
      ∀ t (M : InducedMap T B π t π₁ (v₁ t))
        (M' : InducedMap T C ρ (u t) ρ₁ (permutedParameter τ (u t))),
        IsIntertwiningIntegral ν.val.measure σ π t M →
        IsIntertwiningIntegral ν.val.measure τ ρ (u t) M' →
        (D t).comp M = M'.comp (E t))
    (hfactors : ∀ L ε L' ε',
      IsInversionPairFactors F ψ ν σ π L ε → IsInversionPairFactors F ψ ν τ ρ L' ε' →
      ∀ t, normalizingNumerator T τ L' (u t) = normalizingNumerator T σ L t ∧
        normalizingDenominator T τ L' ε' (u t) = normalizingDenominator T σ L ε t)
    {s : Fin B.length → ℂ} (hreg : IsNormalizedHolomorphicAt F ψ ν τ ρ (u s)) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  subst u
  let u := affineExponents f b
  let u₁ t := permutedParameter (B := C) τ (u t)
  obtain ⟨R, ⟨L', ε', M', hL', hM', hR⟩, hRs⟩ := hreg
  obtain ⟨L, ε, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ σ
  obtain ⟨M, hM⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ σ
  let := F.canonicalTopologicalData.topology
  let post (t : Fin B.length → ℂ) :
      InducedMap T (permutedShape C τ) ρ₁ (u₁ t) ρ₁ (u₁ t) :=
    Representation.IntertwiningMap.id (induced T (permutedShape C τ) ρ₁ (u₁ t)).representation
  let Q : RationalFamily π ρ₁ id u₁ :=
    R.affinePullback f b E post Ec (LinearMap.id) hEc (fun _ _ => rfl) ⟨s, hRs⟩
  have hQden (t : Fin B.length → ℂ) : Q.denAt t = R.denAt (u t) :=
    R.affinePullback_denAt f b E post Ec (LinearMap.id) hEc (fun _ _ => rfl) ⟨s, hRs⟩ t
  have hQnum (t : Fin B.length → ℂ) : Q.num t = (R.num (u t)).comp (E t) := by
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext fun _ => rfl
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hMc : ∃ a : ℝ, ∀ t ∈ convergenceChamber σ a, M.IsRegularAt t ∧
      IsIntertwiningIntegral ν.val.measure σ π t (M.value t) := hM
  have hM'c : ∃ a : ℝ, ∀ t ∈ convergenceChamber τ a, M'.IsRegularAt t ∧
      IsIntertwiningIntegral ν.val.measure τ ρ t (M'.value t) := hM'
  obtain ⟨a, ha⟩ := hMc
  obtain ⟨a', ha'⟩ := hM'c
  obtain ⟨c, hc⟩ := hchamber a a'
  have hNz := isOpen_dense_normalizingNumerator T σ L hL.ne_zero
  let U := convergenceChamber σ c ∩ {t | normalizingNumerator T σ L t ≠ 0}
  have hU : IsOpen U := (isOpen_convergenceChamber σ c).inter hNz.1
  have hUne : U.Nonempty := dense_iff_inter_open.mp hNz.2 _
    (isOpen_convergenceChamber σ c) (convergenceChamber_nonempty σ c)
  refine holomorphic_of_chamberNumerator hL hM Q D Dc hD hDc hU hUne
    (fun t ht => ⟨(ha t (hc t ht.1).1).1, ht.2⟩) ?_ (ne_of_eq_of_ne (hQden s) hRs)
  intro t ht
  obtain ⟨hMt, hMtint⟩ := ha t (hc t ht.1).1
  obtain ⟨hM't, hM'tint⟩ := ha' (u t) (hc t ht.1).2
  obtain ⟨hNa, hNb⟩ := hfactors L ε L' ε' hL hL' t
  have hSquare := hsquare t (M.value t) (M'.value (u t)) hMtint hM'tint
  have hscaled : normalizingNumerator T τ L' (u t) • R.num (u t) =
      (R.denAt (u t) * normalizingDenominator T τ L' ε' (u t)) • M'.value (u t) := by
    apply smul_right_injective _ hM't
    dsimp only
    rw [smul_comm (M'.denAt _) (normalizingNumerator T τ L' (u t)),
      smul_comm (M'.denAt _) (R.denAt (u t) * normalizingDenominator T τ L' ε' (u t)),
      ← M'.num_eq_smul_value hM't, smul_smul]
    exact hR (u t)
  have h := congrArg (fun A => A.comp (E t)) hscaled
  rw [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.smul_comp,
    ← hSquare, ← hQnum, ← hQden, hNa, hNb] at h
  rw [mul_comm (normalizingNumerator T σ L t), ← smul_smul,
    M.num_eq_smul_value hMt, Representation.IntertwiningMap.comp_smul,
    smul_comm (Q.denAt t * _) (M.denAt t)]
  exact congrArg (M.denAt t • ·) h

end Langlands.NormalizedIntertwining
