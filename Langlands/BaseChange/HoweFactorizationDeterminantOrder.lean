import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant
import Langlands.BaseChange.PadicSubfieldNormalization
import Langlands.Galois.Local.UnramifiedCriterionProof

/-! # Determinant orders in a tame Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField GeneralLinear ValuativeRel Weil.Local
open scoped IntermediateField

universe u v

/-- In any basis, the determinant of multiplication by a field unit is its norm. -/
theorem determinant_multiplicationMatrix {A : Type u} [Field A]
    {L : Type v} [Field L] [Algebra A L] {n : ℕ}
    (b : Module.Basis (Fin n) A L) (x : Lˣ) :
    (determinant (multiplicationMatrix b x) : A) = Algebra.norm A (x : L) :=
  (Algebra.norm_eq_matrix_det b (x : L)).symm

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) L K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel

/-- For `γ = δγ'` with minimal `δ` and an integer unit `γ'`, the determinant order
`a` over `E` satisfies `e * a = m * d` and `m / gcd(m, |a|) = e`, where `e` is the
ramification index of `F(δ)/F` and `d` is the order of `δ` in `F(δ)`.
The determinant of `γ'` over `EF(δ)` has order zero. -/
def HoweFactorizationDeterminantOrderStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) (γ δ : K.Carrierˣ)
    (y : (subfieldIntegers F.Carrier K.Carrier)ˣ),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    γ = δ * subfieldIntegerUnits K.Carrier y →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let M := E ⊔ D
    let z := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let e := subfieldRamificationIndex F.Carrier D
    let d := (intermediatePadicField F K D).canonicalTopologicalData.ord z
    IsMinimalOver F.Carrier D z →
    ∀ (m m' : ℕ) (b : Module.Basis (Fin m) E K.Carrier)
      (b' : Module.Basis (Fin m') M K.Carrier),
    let a := (intermediatePadicField F K E).canonicalTopologicalData.ord
      (determinant (multiplicationMatrix b γ) : E)
    e ∣ m ∧
      (e : ℤ) * a = (m : ℤ) * d ∧
      m / Nat.gcd m a.natAbs = e ∧
      (intermediatePadicField F K M).canonicalTopologicalData.ord
        (determinant (multiplicationMatrix b' (subfieldIntegerUnits K.Carrier y)) : M) = 0

set_option maxHeartbeats 1000000 in
/-- Proof of `HoweFactorizationDeterminantOrderStatement`. -/
theorem howeFactorizationDeterminantOrder : HoweFactorizationDeterminantOrderStatement.{u, v} := by
  intro p _ F K _ _ _ E γ δ y he hγ D M z e d hmin m m' b b' a
  let EP := intermediatePadicField F K E
  let DP := intermediatePadicField F K D
  let MP := intermediatePadicField F K M
  let TF := F.canonicalTopologicalData
  let TE := EP.canonicalTopologicalData
  let TD := DP.canonicalTopologicalData
  let TK := K.canonicalTopologicalData
  let eEK := subfieldRamificationIndex E K.Carrier
  let eDK := subfieldRamificationIndex D K.Carrier
  let ι := IsScalarTower.toAlgHom (Padic p) E K.Carrier
  let fEK := extensionResidueDegree EP K ι
  let s := eDK * fEK
  have hFD : TF.ramificationIndex * e = TD.ramificationIndex :=
    subfieldRamificationIndex_mul_padicRamificationIndex F DP
  have hDK : TD.ramificationIndex * eDK = TK.ramificationIndex :=
    subfieldRamificationIndex_mul_padicRamificationIndex DP K
  have hEK : TE.ramificationIndex * eEK = TK.ramificationIndex :=
    subfieldRamificationIndex_mul_padicRamificationIndex EP K
  have heEK : e * eDK = eEK := by
    apply Nat.eq_of_mul_eq_mul_left TF.ramificationIndex_pos
    change TF.ramificationIndex = TE.ramificationIndex at he
    rw [← he] at hEK
    rw [← mul_assoc, hFD, hDK, hEK]
  have hdim : Module.finrank E K.Carrier = m := by
    simpa using Module.finrank_eq_card_basis b
  have hm : m = e * s := by
    have h := PadicField.ramificationIndex_mul_extensionResidueDegree EP K ι
    change TK.ramificationIndex * fEK = Module.finrank E K.Carrier * TE.ramificationIndex at h
    rw [← hEK, ← heEK, hdim] at h
    apply Nat.eq_of_mul_eq_mul_left TE.ramificationIndex_pos
    rw [mul_comm TE.ramificationIndex m, ← h]
    change (TE.ramificationIndex * (e * eDK)) * fEK = TE.ramificationIndex * (e * (eDK * fEK))
    ac_rfl
  have hres : TK.residueDegree = TE.residueDegree * fEK := by
    have h := extensionResidueCardinality EP K ι
    change TK.residueCardinality = TE.residueCardinality ^ fEK at h
    rw [TK.residueCardinality_eq_pow, TE.residueCardinality_eq_pow, ← pow_mul] at h
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h
  have hordδ : TK.ord (δ : K.Carrier) = (eDK : ℤ) * d := by
    have h := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap DP K TD TK z
    change (TD.ramificationIndex : ℤ) * TK.ord (δ : K.Carrier) =
      (TK.ramificationIndex : ℤ) * d at h
    rw [← hDK, Nat.cast_mul, mul_assoc] at h
    exact mul_left_cancel₀ (by exact_mod_cast TD.ramificationIndex_pos.ne') h
  have hy : TK.ord (subfieldIntegerUnits K.Carrier y : K.Carrier) = 0 :=
    ord_subfieldIntegerUnit F K y
  have hordγ : TK.ord (γ : K.Carrier) = (eDK : ℤ) * d := by
    rw [hγ, Units.val_mul, TK.ord_mul (Units.ne_zero δ) (Units.ne_zero _), hy, add_zero, hordδ]
  have ha : a = (s : ℤ) * d := by
    have h := LocalClassField.residueDegree_mul_ord_relative_norm EP K TE TK (γ : K.Carrier)
    have hanorm : a = TE.ord (Algebra.norm E (γ : K.Carrier)) :=
      congrArg TE.ord (determinant_multiplicationMatrix b γ)
    rw [← hanorm, hres, hordγ, Nat.cast_mul] at h
    apply mul_left_cancel₀ (show (TE.residueDegree : ℤ) ≠ 0 by
      exact_mod_cast TE.residueDegree_pos.ne')
    calc
      _ = (TE.residueDegree : ℤ) * fEK * ((eDK : ℤ) * d) := h
      _ = _ := by
        change _ = (TE.residueDegree : ℤ) * ((↑(eDK * fEK) : ℤ) * d)
        rw [Nat.cast_mul]
        ring
  have hcop : Nat.Coprime d.natAbs e := by
    obtain ⟨ν, hν, hc, _⟩ := hmin.2
    have hval := subfieldNormalizedValuation_eq_padicOrd F DP z
      (show z ≠ 0 from fun hz => Units.ne_zero δ (congrArg Subtype.val hz))
    have hdν : d = ν := WithTop.coe_injective (hval.symm.trans hν)
    rwa [hdν]
  have hs : 0 < s := by
    have hmpos : 0 < m := hdim ▸ (Module.finrank_pos : 0 < Module.finrank E K.Carrier)
    exact Nat.pos_of_ne_zero (fun hz => by rw [hm, hz, mul_zero] at hmpos; omega)
  refine ⟨⟨s, hm⟩, ?_, ?_, ?_⟩
  · rw [ha, hm, Nat.cast_mul e s, mul_assoc]
  · rw [hm, ha, Int.natAbs_mul, Int.natAbs_natCast, mul_comm e s, Nat.gcd_mul_left,
      hcop.symm.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hs]
  · rw [determinant_multiplicationMatrix]
    exact (LocalClassField.ord_relative_norm_units_eq_zero_iff MP K
      MP.canonicalTopologicalData TK (subfieldIntegerUnits K.Carrier y)).mpr hy

end Langlands.BaseChange
