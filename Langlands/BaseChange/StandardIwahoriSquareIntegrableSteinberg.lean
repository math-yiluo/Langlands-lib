import Langlands.BaseChange.StandardIwahoriSegmentBase
import Langlands.BaseChange.CyclicCenteredSteinberg
import Langlands.LocalField.SmoothCharacterNormProof
import Langlands.Representation.Classification.CenteredUnitarySegmentParametrization
import Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.GodementJacquet.TateCharacterReduction

/-! # Square-integrable representations with standard Iwahori fixed vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Classification GeneralLinear ValuativeRel
open CyclicCenteredSteinberg Unramified
open scoped NNReal

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private theorem parahoric_le_determinantNorm_ker {n : ℕ} (hn : 0 < n) (b : Fin n → ℕ) :
    J0 F.Carrier b ≤ ((T).determinantNorm n).ker := by
  cases n with
  | zero => omega
  | succ n =>
    intro g hg
    change (T).determinantNorm (n + 1) g = 1
    apply Units.ext
    apply NNReal.eq
    change (T).normalizedAbs (determinant g : F.Carrier) = 1
    exact ((T).normalizedAbs_eq_one_iff_valuation_eq_one _).mpr
      (IwahoriSliceTrace.valuation_det_of_mem_J0 hg)

private theorem rankOne_scalar_mem_Iwahori (a : (T).normalizedAbsUnits.ker) :
    scalar (n := 1) a.val ∈ J0 F.Carrier (Fin.val : Fin 1 → ℕ) := by
  have hintegral (b : (T).normalizedAbsUnits.ker) :
      InOrd (Fin.val : Fin 1 → ℕ)
        ((scalar (n := 1) b.val : GeneralLinear 1 F.Carrier) : Matrix (Fin 1) (Fin 1) F.Carrier) := by
    have h := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ))
      (MonoidHom.mem_ker.mp b.property)
    have hval : valuation F.Carrier (b.val : F.Carrier) = 1 :=
      ((T).normalizedAbs_eq_one_iff_valuation_eq_one _).mp h
    intro i j
    have hij : j = i := Subsingleton.elim _ _
    subst j
    simp [Matrix.GeneralLinearGroup.coe_scalar, hval]
  exact ⟨hintegral a, by simpa only [Subgroup.coe_inv, map_inv] using hintegral a⁻¹⟩

private theorem rankOne_unitary_parameter
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1))
    (hu : IsUnitarizable A.obj.representation)
    (hfix : fixedVectors A.obj.representation (J0 F.Carrier (Fin.val : Fin 1 → ℕ)) ≠ ⊥) :
    ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ Nonempty (A.obj.representation.Equiv
      (RankinSelberg.rankOneCharacter ((T).unramifiedCharacter z))) := by
  obtain ⟨η, ⟨e⟩⟩ := GodementJacquet.exists_tateCharacterModel A.obj.representation
    A.property.2.1 A.property.1
  let χ : F.Carrierˣ →* ℂˣ := ↑η
  have hact (g : GeneralLinear 1 F.Carrier) (x : A.obj) :
      A.obj.representation g x = (χ (determinant g) : ℂ) • x := by
    apply e.injective
    rw [map_smul]
    exact LinearMap.congr_fun (e.isIntertwining' g) x
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp hfix
  have hχ : (T).IsUnramifiedCharacter χ := by
    intro a ha
    let g : GeneralLinear 1 F.Carrier := scalar a
    have hdet : determinant g = a := by simp [g, Matrix.GeneralLinearGroup.det_scalar]
    have h := hx ⟨g, rankOne_scalar_mem_Iwahori F ⟨a, ha⟩⟩
    change A.obj.representation g x = x at h
    rw [hact, hdet] at h
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact smul_left_injective ℂ hx₀ (h.trans (one_smul ℂ x).symm)
  let z := χ (T).uniformizerUnit
  have hz : ‖(z : ℂ)‖ = 1 := by
    apply UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable hu
      (g := scalar (n := 1) (T).uniformizerUnit) _ hx₀
    intro y
    simpa [z, Matrix.GeneralLinearGroup.det_scalar] using hact (scalar (T).uniformizerUnit) y
  refine ⟨z, hz, ?_⟩
  rw [← (T).eq_unramifiedCharacter χ hχ]
  exact ⟨e⟩

private theorem shiftedCharacter (n : ℕ) (z : ℂˣ) (s : ℝ) :
    (T).determinantUnramifiedCharacter n (CyclicRankOneSegmentHead.shiftedParameter F z s) =
      (T).determinantPowerCharacter n s * (T).determinantUnramifiedCharacter n z := by
  rw [CyclicRankOneSegmentHead.shiftedParameter, (T).determinantUnramifiedCharacter_mul,
    ← (T).realPowerDeterminant_eq_unramifiedCharacter]

set_option maxHeartbeats 850000 in
private theorem centeredHead_equiv_of_unitaryBase (d : ℕ)
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1))
    (P : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (z : ℂˣ) (e : A.obj.representation.Equiv
      (RankinSelberg.rankOneCharacter ((T).unramifiedCharacter z)))
    (hP : IsIrreducibleHead ((T).segmentInduced A.obj (d + 1) Nat.one_pos).representation
      ((T).segmentFactor P ((((d + 1 : ℕ) : ℝ) - 1) / 2)).representation) :
    Nonempty (P.representation.Equiv
      (twist ((T).determinantUnramifiedCharacter ((d + 1) * 1) z)
        (centeredHead.{u,v} F d).representation)) := by
  let s : ℝ := (((d + 1 : ℕ) : ℝ) - 1) / 2
  let w := CyclicRankOneSegmentHead.shiftedParameter F z s
  let χ : Induction.SmoothCharacter ℂ F.Carrierˣ :=
    ⟨(T).unramifiedCharacter w, (T).isOpen_ker_unramifiedCharacter w⟩
  let D := centeredInitial.{u,v} F d
  let ψ := (T).determinantUnramifiedCharacter ((d + 1) * 1) w
  let D' := D.obj.twist ((T).determinantUnramifiedCharacter 1 w)
    ((T).isOpen_ker_determinantUnramifiedCharacter 1 w)
  have hD (g : GeneralLinear 1 F.Carrier) (x : D.obj) :
      D.obj.representation g x = ((T).determinantPowerCharacter 1 (-s) g : ℂ) • x := by
    change ((T).determinantPowerCharacter 1 (-s) g : ℂ) •
      (Unramified.character F (1 : ℂˣ) (determinant g) : ℂ) • x = _
    simp only [Unramified.character_apply, one_zpow, Units.val_one, one_smul]
  let eD : A.obj.representation.Equiv D'.representation :=
    Representation.Equiv.mk (e.toLinearEquiv.trans (centeredInitialLine F d).symm) (by
      intro g
      apply LinearMap.ext
      intro x
      have he := LinearMap.congr_fun (e.isIntertwining' g) x
      change e (A.obj.representation g x) =
        ((T).determinantUnramifiedCharacter 1 z g : ℂ) • e x at he
      change (centeredInitialLine F d).symm (e (A.obj.representation g x)) =
        ((T).determinantUnramifiedCharacter 1 w g : ℂ) •
          D.obj.representation g ((centeredInitialLine F d).symm (e x))
      rw [he, map_smul, hD, smul_smul, shiftedCharacter]
      have hneg : (T).determinantPowerCharacter 1 (-s) =
          ((T).determinantPowerCharacter 1 s)⁻¹ :=
        realPowerCharacter_neg _ _
      rw [hneg, ← Units.val_mul, ← MonoidHom.mul_apply]
      simp [mul_comm, mul_left_comm]
      rfl)
  let eInd := ((T).segmentInducedCharacterTwistEquiv D.obj (d + 1) Nat.one_pos χ
      ((T).isOpen_ker_determinantUnramifiedCharacter 1 w)).trans
    (SmoothRep.equivOfIso ((T).segmentInducedIso (SmoothRep.mkIso eD.symm) (d + 1) Nat.one_pos))
  have hQ := ((T).isSegmentHead_iff (CyclicRankOneSegmentHead.segment F D d)
    (centeredHead.{u,v} F d) D rfl).mp (centeredHead_isSegmentHead F d)
  have hQ' := ((isIrreducibleHead_twist_iff ψ _ _).mpr hQ).of_equiv eInd
  obtain ⟨hi, q, hq, _⟩ := hP
  obtain ⟨E⟩ := hQ'.nonempty_equiv_of_quotient hi q hq
  let ν := (T).determinantPowerCharacter ((d + 1) * 1) s
  have hψ : ψ = ν * (T).determinantUnramifiedCharacter ((d + 1) * 1) z :=
    shiftedCharacter F _ _ _
  have hcancel : ν⁻¹ * ψ = (T).determinantUnramifiedCharacter ((d + 1) * 1) z := by
    rw [hψ]
    exact inv_mul_cancel_left ν ((T).determinantUnramifiedCharacter ((d + 1) * 1) z)
  have hE := twistEquiv ν⁻¹ E
  change (twist ν⁻¹ (twist ν P.representation)).Equiv
    (twist ν⁻¹ (twist ψ (centeredHead.{u,v} F d).representation)) at hE
  rw [twist_inv_twist, twist_twist, hcancel] at hE
  exact ⟨hE⟩

private def equiv_rankCast {a b : ℕ} (h : a = b)
    (P : SmoothRep.{0, u, max u v} ℂ (GeneralLinear b F.Carrier))
    (Q : SmoothRep.{0, u, max u v} ℂ (GeneralLinear a F.Carrier)) (z : ℂˣ)
    (e : (h.symm ▸ P).representation.Equiv (twist ((T).determinantUnramifiedCharacter a z)
      Q.representation)) :
    P.representation.Equiv (twist ((T).determinantUnramifiedCharacter b z)
      ((Derivative.generalLinearRankCast T h).obj Q).representation) := by
  cases h
  exact e

private theorem fixedVectors_rankCast {a b : ℕ} (h : a = b)
    (P : SmoothRep.{0, u, max u v} ℂ (GeneralLinear b F.Carrier))
    (hfix : fixedVectors P.representation
      (J0 F.Carrier (blkOf (BlockShape.singletons b))) ≠ ⊥) :
    fixedVectors (h.symm ▸ P).representation
      (J0 F.Carrier (blkOf (BlockShape.singletons a))) ≠ ⊥ := by
  cases h
  exact hfix

/-- Every irreducible square-integrable representation with a nonzero standard
Iwahori fixed space is a unitary unramified determinant twist of the centered Steinberg. -/
def StandardIwahoriSquareIntegrableSteinbergStatement : Prop :=
  ∀ (d : ℕ) (P : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (d + 1) F.Carrier)),
    P.representation.IsIrreducible → (T).IsSquareIntegrable P.representation →
    fixedVectors P.representation (J0 F.Carrier (blkOf (BlockShape.singletons (d + 1)))) ≠ ⊥ →
    ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ Nonempty (P.representation.Equiv
      (twist ((T).determinantUnramifiedCharacter (d + 1) z)
        (steinberg.{u,v} F d).representation))

set_option maxHeartbeats 1500000 in
theorem standardIwahoriSquareIntegrableSteinberg :
    StandardIwahoriSquareIntegrableSteinbergStatement.{u,v} F := by
  intro d P hi hsi hfix
  obtain ⟨Δ, h, A, hA, hu, hJ⟩ := exists_centeredUnitarySegmentHead_of_isSquareIntegrable
    F T (d + 1) (Nat.succ_pos d) P hi hsi
  have hfixP := fixedVectors_rankCast F h P hfix
  have hfixJ : fixedVectors
      ((T).segmentFactor (h.symm ▸ P) (((Δ.length : ℝ) - 1) / 2)).representation
      (J0 F.Carrier (blkOf (BlockShape.singletons Δ.degree))) ≠ ⊥ := by
    change fixedVectors (twist ((T).determinantPowerCharacter Δ.degree _)
      (h.symm ▸ P).representation) _ ≠ ⊥
    rw [fixedVectors_twist_eq_of_le_ker _ _ _ (fun g hg =>
      ker_le_realPowerCharacter_ker _ _ (parahoric_le_determinantNorm_ker F Δ.degree_pos _ hg))]
    exact hfixP
  obtain ⟨hr, hfixA⟩ := standardIwahoriSegmentBase T Δ _ A hJ.isSegmentQuotient hA hfixJ
  have hhead := ((T).isSegmentHead_iff Δ _ A hA).mp hJ
  obtain ⟨⟨r, hrpos, cls⟩, l, hl⟩ := Δ
  change r = 1 at hr
  subst r
  have hl' : l = d + 1 := by
    change l * 1 = d + 1 at h
    omega
  subst l
  obtain ⟨z, hz, ⟨e⟩⟩ := rankOne_unitary_parameter F A hu hfixA
  let P' := h.symm ▸ P
  obtain ⟨E⟩ := centeredHead_equiv_of_unitaryBase F d A P' z e hhead
  exact ⟨z, hz, ⟨equiv_rankCast F (Nat.mul_one (d + 1)) P (centeredHead F d) z E⟩⟩

end Langlands.BaseChange
