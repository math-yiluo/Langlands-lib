import Langlands.Representation.RankinSelberg.PairGammaOrder

/-! # Real gamma orders at nonpositive points for unitary generic pairs -/

noncomputable section

set_option autoImplicit false

universe uF uV uW

namespace Langlands.RankinSelberg

open Classification GeneralLinear HarmonicAnalysis LocalFactor Polynomial Whittaker
open Langlands.Global.PoleComparison

section Local

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option maxHeartbeats 800000 in
/-- At a nonpositive real argument, the gamma order of a unitary generic pair
is the root multiplicity of the forward L-polynomial. -/
theorem meromorphicOrderAt_unitaryGenericGamma_of_nonpos {r s : ℕ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (s + 1) F.Carrier) W)
    (hπ : IsGeneric ψ r π) (hτ : IsGeneric ψ s τ)
    (hπu : IsUnitarizable π) (hτu : IsUnitarizable τ)
    {P : ℂ[X]} (hP : IsPadicSymmetricLPolynomial F ψ ν.val π τ P)
    {G : RatFunc ℂ} (hG : IsPadicSymmetricGammaFactor F ψ ν.val π τ G)
    {x : ℝ} (hx : x ≤ 0) :
    meromorphicOrderAt (rationalSpectralValue F.canonicalTopologicalData.residueCardinality G)
        (x : ℂ) =
      (P.rootMultiplicity (spectralPoint F.canonicalTopologicalData.residueCardinality
        (x : ℂ)) : ℤ) := by
  let T := F.canonicalTopologicalData
  let Pd := genericSymmetricDualLPolynomial F ψ ν.val π τ hπ hτ
  let ε := genericSymmetricEpsilonData F ψ ν.val ν.property π τ hπ hτ
  have hPd : IsPadicSymmetricLPolynomial F (ψ.scale (-1)) ν.val
      (inverseTransposePullback π) (inverseTransposePullback τ) Pd :=
    genericSymmetricDualLPolynomial_isPadic F ψ ν.val π τ hπ hτ
  have hcanonical := genericSymmetricLPolynomial_isPadic F ψ ν.val π τ hπ hτ
  have hExpr : G = rationalGammaExpression (residueReflection F) ε.1 ε.2 P Pd := by
    rw [hP.unique hcanonical]
    exact (genericSymmetricGammaFactor_eq F ψ ν.val ν.property π τ hπ hτ hG).symm.trans
      (genericSymmetricGammaFactor_eq_expression F ψ ν.val ν.property π τ hπ hτ)
  have hx' : 1 ≤ (1 - (x : ℂ)).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hn : Pd.eval (spectralPoint T.residueCardinality (1 - (x : ℂ))) ≠ 0 :=
    UnitaryGeneric.unitaryGenericLPolynomialNonvanishing p F (ψ.scale (-1))
      (DominantRankTransport.negatedSelfDualHaar F ψ ν) r s
      (inverseTransposePullback π) (inverseTransposePullback τ)
      (HighlyRamified.isGeneric_inverseTransposePullback F ψ π hπ) (hπu.comp _)
      (HighlyRamified.isGeneric_inverseTransposePullback F ψ τ hτ) (hτu.comp _)
      Pd hPd _ hx'
  rw [hExpr, meromorphicOrderAt_rationalGammaExpression T.residueCardinality
    T.residueCardinality_gt_one _ _ (coe_residueReflection F) _ P Pd
    (ne_zero_of_coeff_zero_eq_one hP.coeff_zero) (ne_zero_of_coeff_zero_eq_one hPd.coeff_zero),
    rootMultiplicity_eq_zero hn, Nat.cast_zero, sub_zero]

private theorem blockRigidity_of_negativeOrders {I : Type uV} [Fintype I] [Nonempty I]
    (len : I → ℕ) (s : I → ℝ) (partner : I → I) (base : I → I → ℂ → ℂ)
    (ε : ℂ → ℂ) (hs : SymmetricBlockData len s partner) (hb : BasePairConditions partner base)
    (hε : ∀ t : ℝ, HolomorphicUnitAt ε (t : ℂ))
    (horder : ∀ t : ℝ, t < 0 →
      meromorphicOrderAt (blockGamma len s base ε) (t : ℂ) ≤ 0) :
    ∀ i, len i = 0 ∧ s i = 0 := by
  classical
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (blockHeight len s) Finset.univ_nonempty
  have hmax' : ∀ i, blockHeight len s i ≤ blockHeight len s a :=
    fun i => hmax i (Finset.mem_univ i)
  have hnonneg := (symmetricBlockShift I len s partner _ hs ⟨a, rfl⟩ hmax').1
  have hextreme := appendixExtremePole I len s partner base ε _ hs hb hε ⟨a, rfl⟩ hmax'
  have hheight : blockHeight len s a = 0 := by
    refine le_antisymm ?_ hnonneg
    by_contra! hpos
    exact not_lt_of_ge (horder _ (by linarith)) hextreme.2.2
  intro i
  have hi := hmax' i
  have hj := hmax' (partner i)
  rw [hheight] at hi hj
  dsimp only [blockHeight] at hi hj
  rw [hs.2.1, hs.2.2.1] at hj
  have hl : (len i : ℝ) = 0 := by
    have := Nat.cast_nonneg (α := ℝ) (len i)
    linarith
  refine ⟨by exact_mod_cast hl, ?_⟩
  rw [hl] at hi hj
  linarith

set_option maxHeartbeats 1400000 in
/-- The real self-pair orders on the nonpositive half-line suffice to recognize
supercuspidality of a generic unitary representation. -/
theorem supercuspidal_of_selfPairGammaOrder_on_nonpos {r : ℕ}
    (π : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (r + 1) F.Carrier))
    (hπ : IsGeneric ψ r π.representation) (hu : IsUnitarizable π.representation)
    {G : RatFunc ℂ}
    (hG : IsPadicSymmetricGammaFactor F ψ ν.val π.representation
      (smoothContragredient π.representation) G)
    (hneg : ∀ t : ℝ, t < 0 → meromorphicOrderAt
      (rationalSpectralValue F.canonicalTopologicalData.residueCardinality G) (t : ℂ) ≤ 0)
    (hzero : meromorphicOrderAt
      (rationalSpectralValue F.canonicalTopologicalData.residueCardinality G) 0 ≤ 1) :
    GeneralLinear.IsSupercuspidal π.representation := by
  let T := F.canonicalTopologicalData
  let J := SmoothRep.universeLift.{uF} π
  have hJ := (Whittaker.isGeneric_iff_of_equiv ψ r π.universeLiftEquiv).mp hπ
  have huJ := (isUnitarizable_iff_of_equiv π.universeLiftEquiv).mp hu
  obtain ⟨B, δ, s, hU, ⟨e⟩⟩ := unitaryGenericExhaustion F T r ψ J hJ huJ
  let d := hU.1.segmentParameters F T
  have hH : SegmentHeadLFactorStatement.{uF, max uF uV, max uF uV} :=
    segmentHeadLFactor_of_squareIntegrable squareIntegrableLFactor squareIntegrableLFactor
  have hpos : 0 < B.length := by
    by_contra! h
    have heq : B.length = 0 := by omega
    simpa [heq] using B.sum_eq
  let : Nonempty (Fin B.length) := ⟨⟨0, hpos⟩⟩
  let eπ := π.universeLiftEquiv.trans (SmoothRep.equivOfIso e)
  obtain ⟨c, m, hgerm⟩ := centeredSegmentFamilyGammaGerm_of_smoothDualGamma
    F ψ ν hH supercuspidalEqualRankLFactor B δ s d (fun i => (hU.1 i).1)
    (fun i => (hU.1 i).2.2.isAdmissible) π.representation eπ hπ.2.2 hG
  obtain ⟨partner, hs, _, hb⟩ :=
    exists_symmetric_centeredSegmentBaseEulerFamily supercuspidalEqualRankLFactor ψ ν hU d
  have hshape := blockRigidity_of_negativeOrders (fun i => (d i).segment.length - 1) s partner
    _ _ hs hb (fun t => epsilonMonomial_holomorphicUnitAt F c m (t : ℂ)) (fun t ht => by
      rw [← IsCenteredSegmentFamilyGammaGerm.order_eq F d hgerm (t : ℂ)]
      exact hneg t ht)
  have hlength (i : Fin B.length) : (d i).segment.length = 1 := by
    have hpos := (d i).segment.length_pos
    have hlen := (hshape i).1
    omega
  have hprod : IsUnitarySupercuspidalProduct.{uF, max uF uV, uV} F T B π.representation :=
    unitarySupercuspidalProduct_of_length_one_zero_exponents F T B δ s d
      (fun i => (hU.1 i).2.1) hlength (fun i => (hshape i).2) π.representation eπ
  let ρ := π.representation
  let ρd := smoothContragredient ρ
  have hπd : IsGeneric ψ r ρd :=
    (Whittaker.isGeneric_iff_of_equiv ψ r (smoothContragredientEquiv π.universeLiftEquiv)).mp
      (isGeneric_contragredient hJ)
  have hud : IsUnitarizable ρd := by
    obtain ⟨a⟩ := hu
    let b := a.smoothDualEquiv (compactOpen_cofinal F T (r + 1)) hπ.2.1
    exact (isUnitarizable_iff_of_conjugateEquiv
      (ρ := ρ) (σ := ρd) b (a.toSmoothDual_apply_action hπ.2.1.1)).mp ⟨a⟩
  have hP := genericSymmetricLPolynomial_isPadic F ψ ν.val ρ ρd hπ hπd
  have hroot := meromorphicOrderAt_unitaryGenericGamma_of_nonpos F ψ ν
    ρ ρd hπ hπd hu hud hP hG (x := 0) le_rfl
  have hle := blockLength_le_selfPairPoleOrder_of_unitarySupercuspidalProduct F ψ ν B hprod hP
  have hpoint : spectralPoint T.residueCardinality 0 = 1 := by simp [spectralPoint]
  rw [Complex.ofReal_zero, hpoint] at hroot
  have hord : lPolynomialPoleOrderAtZero (genericSymmetricLPolynomial F ψ ν.val ρ ρd hπ hπd) ≤ 1 := by
    rw [hroot] at hzero
    exact_mod_cast hzero
  have hlen : B.length = 1 := by omega
  let i := B.singleBlockIndex hlen
  obtain ⟨A, _, ⟨a⟩⟩ := hprod
  let b := T.singleBlockNormalizedProductEquiv B hlen
    (fun j => (A j).obj.representation) (fun j => (A j).obj.isSmooth) i
  have hTransport {n : ℕ} (h : n = r + 1)
      {X : Type (max uF uV)} [AddCommGroup X] [Module ℂ X]
      (σ : Representation ℂ (GeneralLinear n F.Carrier) X)
      (hsc : GeneralLinear.IsSupercuspidal σ) :
      GeneralLinear.IsSupercuspidal (σ.comp
        (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm.toMonoidHom) := by
    subst n
    rw [GeneralLinear.reindex_finCongr_rfl]
    change GeneralLinear.IsSupercuspidal (σ.comp (MonoidHom.id _))
    simpa only [MonoidHom.comp_id] using hsc
  exact (GeneralLinear.isSupercuspidal_iff_of_equiv (a.trans b)).mpr
    (hTransport (B.singleBlock_size hlen i) (A i).obj.representation (A i).property.2)

end Local

end Langlands.RankinSelberg
