import Langlands.Representation.NormalizedIntertwining.DiscretePairNormalizingPolynomial

/-! # Rankin–Selberg roots on the cut lines -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis RankinSelberg Classification LocalFactor Whittaker
open PadicField.TopologicalData
open _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance cutLFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance cutLGroupTopology (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearTopologicalGroup n

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option Elab.async false in
set_option maxHeartbeats 1500000 in
private theorem supercuspidalPairPolynomial_eval_eq_zero_of_twist
    {n m : ℕ} (hn : 0 < n)
    (A : SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := n))
    (A' : SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := m))
    (h : m = n) (z : ℂ)
    (he : Nonempty (SmoothRep.twist
      ((T).determinantComplexPower n z) ((T).isOpen_ker_determinantComplexPower n z)
      A.obj ≅ h ▸ A'.obj))
    {R : ℂ[X]} (hR : IsPadicRankLPolynomial F ψ ν.val A.obj.representation
      (smoothContragredient A'.obj.representation) R) :
    R.eval (spectralPoint (T).residueCardinality z) = 0 := by
  subst m
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let q := (T).residueCardinality
  let χ := (T).unramifiedCharacter (spectralParameter q (T).residueCardinality_real_pos z)
  have hχ (x : F.Carrierˣ) : (χ x : ℂ) = ((T).normalizedAbs (x : F.Carrier) : ℂ) ^ z := by
    simpa only [χ, q, (T).determinantNorm_scalar, pow_one, (T).normalizedAbsUnits_coe,
      determinantComplexPower, determinantUnramifiedCharacter, MonoidHom.comp_apply,
      GeneralLinear.determinant, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] using
      (T).determinantComplexPower_apply 1 z (GeneralLinear.scalar x)
  let hcof := compactOpen_cofinal F T (r + 1)
  have hi := (A'.obj.isIrreducible_contragredient_iff hcof A'.property.2.1).mpr A'.property.1
  have hsc := isSupercuspidal_smoothContragredient F T
    (r + 1) A'.obj A'.obj.representation A'.property.2
  have hw := SupercuspidalLFactorCharacterization.isOfWhittakerType_of_isSupercuspidal
    F ψ r A'.obj.contragredient hi hsc
  obtain ⟨S, hS, hSR⟩ := supercuspidalEqualRankLFactor p F ψ ν r
    A.obj.representation (smoothContragredient A'.obj.representation)
    A.property.1 A.property.2 hi hw
  have hR' := (isPadicSymmetricLPolynomial_of_le le_rfl).mp (isPadicRankLPolynomial_succ.mp hR)
  have hm : spectralPoint q (-z) ∈ S := by
    refine (hS _).mpr ⟨-z, rfl, χ, fun x => ?_, ?_⟩
    · rw [neg_neg]
      exact hχ x
    · obtain ⟨e⟩ := he
      have hbij := (smoothAdmissibleDuality (V := A'.obj) hcof).2
        A'.obj.representation A'.property.2.1
      exact ⟨(SmoothRep.equivOfIso e).trans
        ((smoothBidual A'.property.2.1.1).ofBijective hbij.2)⟩
  rw [hR'.unique hSR, eval_prod]
  refine Finset.prod_eq_zero hm ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X,
    ← RankinSelberg.spectralPoint_add (T).residueCardinality_gt_one, add_neg_cancel]
  simp [RankinSelberg.spectralPoint]

private theorem cutLPolynomial_of_tempered
    {n m : ℕ} {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {L : ℂ[X]} (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ L)
    (hπ : π.IsIrreducible) (htπ : (T).IsTempered π.representation)
    (hσ : σ.IsIrreducible) (htσ : (T).IsTempered σ.representation) :
    IsPadicRankLPolynomial F ψ ν.val π.representation σ.representation L := by
  cases n with
  | zero => exact False.elim hL
  | succ n =>
    cases m with
    | zero => exact False.elim hL
    | succ m =>
      obtain ⟨d, ⟨e⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos n) π hπ htπ
      obtain ⟨d', ⟨e'⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos m) σ hσ htσ
      exact (IsPadicSymmetricLPolynomial.congr_equiv e e').mp
        (hL.2.2 d d' ⟨hπ, e.toIntertwiningMap, e.surjective⟩
          ⟨hσ, e'.toIntertwiningMap, e'.surjective⟩)

set_option Elab.async false in
/-- On each cut line, an imaginary determinant twist identifying the centered
bases forces a root of the unshifted block-pair polynomial. -/
def DiscretePairCutLPolynomialStatement : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} T B)
    (d : ∀ i, SquareIntegrableSegmentParameter.{uF, uV} F T (B.size i) (π i)),
    (∀ i, (π i).IsIrreducible ∧ (T).IsSquareIntegrable (π i).representation) →
    ∀ (i j : Fin B.length) {L : ℂ[X]},
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (π i) (contragredientBlock π j) L →
      ∀ (z : ℂ) (k : Fin (min (d i).segment.length (d j).segment.length)),
        z.re = (k.val : ℝ) - (((d i).segment.length + (d j).segment.length - 2 : ℝ) / 2) →
        ∀ (h : (d j).segment.rank = (d i).segment.rank),
          Nonempty (SmoothRep.twist
            ((T).determinantComplexPower (d i).segment.rank (Complex.I * (z.im : ℂ)))
            ((T).isOpen_ker_determinantComplexPower (d i).segment.rank (Complex.I * (z.im : ℂ)))
            (d i).base.obj ≅ h ▸ (d j).base.obj) →
          L.eval (spectralPoint (T).residueCardinality z) = 0

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3500000 in
theorem discretePairCutLPolynomial : DiscretePairCutLPolynomialStatement.{uF, uV} F ψ ν := by
  intro N B π d hπ i j L hL z k hk h he
  let q := (T).residueCardinality
  have htem (l : Fin B.length) : (T).IsTempered (π l).representation :=
    Unramified.isTempered_of_isSquareIntegrable F T (hπ l).2
  have hdual : (contragredientBlock π j).IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal F T (B.size j))
      (π j) (htem j).isAdmissible).2 (hπ j).1
  have hL' := cutLPolynomial_of_tempered F ψ ν hL (hπ i).1 (htem i) hdual
    (htem j).smoothContragredient
  let E := (centeredSegmentBaseEulerFamily supercuspidalEqualRankLFactor ψ ν d i j).data
  have hE := centeredSegmentBaseEulerFamily_certified F ψ ν d supercuspidalEqualRankLFactor i j
  have hroot : E.polynomial.eval (spectralPoint q (Complex.I * (z.im : ℂ))) = 0 :=
    supercuspidalPairPolynomial_eval_eq_zero_of_twist F ψ ν (d i).segment.rank_pos
      (d i).base (d j).base h _ he hE
  let J := Fin (min (d i).segment.length (d j).segment.length)
  let shift (a : J) : ℝ := ((d i).segment.length + (d j).segment.length - 2) / 2 - (a : ℕ)
  have heval : L.eval (spectralPoint q z) =
      ∏ a : J, E.polynomial.eval (spectralPoint q (z + (shift a : ℂ))) := by
    have hp := reciprocalProduct_of_squareIntegrableSegmentParameters F ψ ν segmentHeadLFactor
      (π i) (contragredientBlock π j) (d i) ((d j).contragredient F T) hE
      0 0 (by simpa only [realPowerTwist_zero] using hL') z
    simp only [SquareIntegrableSegmentParameter.contragredient_segment, Segment.dual_length,
      add_zero] at hp
    apply inv_injective
    simpa only [Finset.prod_inv_distrib, E, J, shift, q] using! hp
  have hz : z + (shift k : ℂ) = Complex.I * (z.im : ℂ) := by
    apply Complex.ext
    · simp [shift, Complex.mul_re]
      linarith
    · simp [Complex.mul_im]
  rw [heval]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hz, hroot])

end Langlands.NormalizedIntertwining
