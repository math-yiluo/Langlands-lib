import Langlands.BaseChange.CyclicInductionGermExistence
import Langlands.BaseChange.CyclicInductionGermReduction
import Langlands.BaseChange.CyclicInductionDegreeOneGerms

/-! # Principal-unit germ comparison by induction on the base rank -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear BushnellKutzko IntermediateField JacquetLanglands LocalClassField MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open CyclicInductionLieParahoricShift
open scoped IntermediateField Matrix

universe v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F K : PadicField.{v} p)

section DegreeOne

variable (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier]

local notation "L" => F.Carrier
local notation "M" => E.Carrier

private theorem degreeOne {n m r : ℕ} (hr : r = 1) (hrp : 0 < r)
    (h : n + 1 = (m + 1) * r) (b : Module.Basis (Fin r) L M)
    (σ : M ≃ₐ[L] M) (hσ : IsCyclicAlgebra σ r)
    (κ : Lˣ →* Circle) (hκ : κ.ker = normSubgroup L M)
    (a : M) (ha : a ≠ 0) (z : GeneralLinear (m + 1) M)
    (hreg : IsRegularSemisimple (restrictionEmbeddingAtRank b h z))
    (hs : z ∈ compactSlopeSet (m + 1) 1 1) :
    let x := restrictionEmbeddingAtRank b h z
    let hF : 1 * (r * (m + 1)) = n + 1 := by rw [one_mul, Nat.mul_comm, h]
    let hE : 1 * (1 * (m + 1)) = m + 1 := by simp
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {πE : 𝒪[M]} (hπE : Irreducible πE)
      (μ : Measure (GeneralLinear (n + 1) L)) [μ.IsHaarMeasure]
      (μ' : Measure (GeneralLinear (m + 1) M)) [μ'.IsHaarMeasure],
    μ (standardMaximalCompact L (n + 1)) = 1 → μ' (standardMaximalCompact M (m + 1)) = 1 →
    ∀ (μT : Measure (glCentralizer x)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (μT' : Measure (glCentralizer z)) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant],
    μT.map Subtype.val = μT'.map (fun t : glCentralizer z => restrictionEmbeddingAtRank b h t.val) →
    ∀ (ν : Measure (LeftQuotient (glCentralizer x))) (ν' : Measure (LeftQuotient (glCentralizer z))),
    IsCompatible (glCentralizer x) μ μT ν → IsCompatible (glCentralizer z) μ' μT' ν' →
    ∀ (g g' : (m + 1).Partition → ℂ),
    IsCyclicCompactGermExpansion.{v,v} F hF hrp Nat.one_pos hπ κ μ x ν 0 1 g →
    IsCyclicCompactGermExpansion.{v,v} E hE Nat.one_pos Nat.one_pos hπE 1 μ' z ν' 0 1 g' →
    ∀ β, inductionTransferFactor b κ σ a z * g β = g' β := by
  subst r
  have hnm : n = m := Nat.succ.inj (h.trans (Nat.mul_one _))
  subst n
  have hz := isRegularSemisimple_of_restrictionEmbedding hσ b
    ((isRegularSemisimple_restrictionEmbeddingAtRank b h z).mp hreg)
  intro x hF hE π hπ πE hπE
  exact cyclicInductionDegreeOneGerms F E h b σ hσ κ hκ a ha z x rfl hz hs hπ hπE

end DegreeOne

section Shift

private theorem multiplication_shift {L M A : Type v} [Field L] [Field M] [Field A]
    [Algebra L M] [Algebra M A] [Algebra L A] [IsScalarTower L M A] {m : ℕ}
    (B : Module.Basis (Fin m) M A) (η : Lˣ) (z x : Aˣ)
    (h : (z : A) = algebraMap L A (η : L) * (1 + (x : A))) :
    ∃ y : Aˣ, (y : A) = 1 + (x : A) ∧
      (multiplicationMatrix B y).val = (multiplicationMatrix B x).val + 1 ∧
      multiplicationMatrix B z = fieldScalar m η * multiplicationMatrix B y := by
  have hn : 1 + (x : A) ≠ 0 := right_ne_zero_of_mul (h ▸ z.ne_zero)
  let y := Units.mk0 _ hn
  refine ⟨y, rfl, ?_, ?_⟩
  · change Algebra.leftMulMatrix B (1 + (x : A)) = Algebra.leftMulMatrix B (x : A) + 1
    rw [map_add, map_one, add_comm]
  · apply Units.ext
    change Algebra.leftMulMatrix B (z : A) =
      algebraMap M (Matrix (Fin m) (Fin m) M) (algebraMap L M (η : L)) *
        Algebra.leftMulMatrix B (1 + (x : A))
    rw [h, map_mul, IsScalarTower.algebraMap_apply L M A, AlgHom.commutes]

end Shift

/-- The compact germ identity for primitive principal units in tame base rank. -/
def CyclicInductionPrincipalGermsStatement : Prop :=
  ∀ [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier],
    Module.finrank F.Carrier K.Carrier < p → CyclicInductionPrincipalGerms F K

section Instances

variable [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]
local notation "A" => K.Carrier
local notation "L" => F.Carrier

private local instance (S : IntermediateField L A) :
    FiniteDimensional (Padic p) S := FiniteDimensional.trans (Padic p) L S

private local instance (S : IntermediateField L A) :
    IsScalarTower (Padic p) S A := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (S : IntermediateField L A) : PadicField p := ⟨S⟩

private local instance (S : IntermediateField L A) : TopologicalSpace S :=
  (intermediatePadicField F K S).canonicalTopologicalData.topology

private local instance (S : IntermediateField L A) : ValuativeRel S :=
  (intermediatePadicField F K S).canonicalTopologicalData.valuativeRel

private local instance (S : IntermediateField L A) : IsNonarchimedeanLocalField S :=
  (intermediatePadicField F K S).canonicalTopologicalData.localField

private local instance (S : IntermediateField L A) (j : ℕ) :
    MeasurableSpace (GeneralLinear j S) := heckeGeneralLinearMeasurable (intermediatePadicField F K S) j

private local instance (S : IntermediateField L A) (j : ℕ) :
    BorelSpace (GeneralLinear j S) := heckeGeneralLinearBorel (intermediatePadicField F K S) j

omit [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier] in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem principalByRank (j : ℕ) (hj : j < p) :
    ∀ P : PadicField.{v} p,
      Module.finrank (Padic p) A / Module.finrank (Padic p) P.Carrier = j →
      CyclicInductionPrincipalGerms P K := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro F hjF _ _ _ E _ EP hu κ hκ hker z hgen hz r N m h B B'
    have hdim : Module.finrank F.Carrier A = j := by
      rw [← Module.finrank_div_finrank_cancel_left_of_nontrivial (Padic p) F.Carrier A]
      exact hjF
    have hm : Module.finrank E A = m := by simpa using Module.finrank_eq_card_basis B'
    have hN : N = j := by
      rw [← hdim, ← Module.finrank_mul_finrank F.Carrier E A, hm, mul_comm, h]
    have hp := hN.trans_lt hj
    have hmpos : 0 < m := hm ▸ (Module.finrank_pos : 0 < Module.finrank E A)
    have hNpos : 0 < N := by rw [h]; exact Nat.mul_pos hmpos Module.finrank_pos
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    intro hB hB' τ hτ a ha heig
    by_cases hr : r = 1
    · intro γ' ρ γ hF hE hreg π hπ πE hπE
      have ha₀ : a ≠ 0 := by intro h0; simp [h0] at ha
      have hv : valuation E γ'.val.det = 1 := valuation_det_multiplicationMatrix_of_unit EP K
        B' z (val_eq_one_of_val_sub_one_lt_one hz)
      have ho : EP.canonicalTopologicalData.ord (determinant γ' : E) = 0 :=
        (ord_eq_zero_iff_valuation_eq_one (determinant γ')).mpr hv
      have hs : γ' ∈ compactSlopeSet (m + 1) 1 1 :=
        multiplicationMatrix_compactSlope_of_detOrder EP K (one_mul (m + 1)) B' z 0 1
          (by simp only [Units.val_one, PadicField.TopologicalData.ord_one, neg_zero])
          (by rw [zero_mul]; exact ho)
      exact degreeOne F EP hr hτ.pos h B τ hτ κ hker a ha₀ γ' hreg hs hπ hπE
    have hnz : (z : A) ∉ Set.range (algebraMap F.Carrier A) := by
      intro hmem
      have hf : Module.finrank F.Carrier F.Carrier⟮(z : A)⟯ = 1 :=
        IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr hmem
      rw [hgen, IntermediateField.finrank_top', hdim, ← hN, h] at hf
      exact hr (Nat.eq_one_of_dvd_one (hf ▸ dvd_mul_left r (m + 1)))
    obtain ⟨η, x, hη, hx, hzx, hgenx, hnon⟩ := cyclicInductionPrincipalUnitFactor F K z hnz hz
    have hgenx' := hgenx.trans hgen
    obtain ⟨y, hy, hmat, heq⟩ := multiplication_shift B' η z x hzx
    let P (x : GeneralLinear (m + 1) E) : Prop :=
      let ρ := restrictionEmbeddingAtRank B h
      let xF := ρ x
      let hF : 1 * (r * (m + 1)) = (n + 1) := by rw [one_mul, Nat.mul_comm]; exact h.symm
      let hE : 1 * (1 * (m + 1)) = (m + 1) := by simp only [one_mul]
      IsRegularSemisimple xF →
      ∀ {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {πE : 𝒪[E]} (hπE : Irreducible πE)
        (μF : Measure (GeneralLinear (n + 1) F.Carrier)) [μF.IsHaarMeasure]
        (μE : Measure (GeneralLinear (m + 1) E)) [μE.IsHaarMeasure],
      μF (standardMaximalCompact F.Carrier (n + 1)) = 1 → μE (standardMaximalCompact E (m + 1)) = 1 →
      ∀ (μTF : Measure (glCentralizer xF)) [μTF.IsHaarMeasure] [μTF.IsMulRightInvariant]
        (μTE : Measure (glCentralizer x)) [μTE.IsHaarMeasure] [μTE.IsMulRightInvariant],
      μTF.map Subtype.val = μTE.map (fun t : glCentralizer x => ρ t.val) →
      ∀ (νF : Measure (LeftQuotient (glCentralizer xF))) (νE : Measure (LeftQuotient (glCentralizer x))),
      IsCompatible (glCentralizer xF) μF μTF νF → IsCompatible (glCentralizer x) μE μTE νE →
      ∀ (gF gE : Nat.Partition (m + 1) → ℂ),
      IsCyclicCompactGermExpansion.{v,v} F hF Module.finrank_pos Nat.one_pos hπ κ μF xF νF 0 1 gF →
      IsCyclicCompactGermExpansion.{v,v} EP hE Nat.one_pos Nat.one_pos hπE 1 μE x νE 0 1 gE →
      ∀ β, inductionTransferFactor B κ τ a x * gF β = gE β
    change P (multiplicationMatrix B' z)
    rw [heq]
    let γ' := fieldScalar (m + 1) η * multiplicationMatrix B' y
    change P γ'
    unfold P
    intro ρ γ hF hE hreg π hπ πE hπE μ _ μ' _ hμ hμ' μT _ _ μT' _ _ hMap ν ν' hν hν'
      g g' hg hg'
    let x' := multiplicationMatrix B' x
    let xF := ρ x'
    have hxreg : IsRegularSemisimple xF := by
      change IsRegularSemisimple (restrictionEmbeddingAtRank B h (multiplicationMatrix B' x))
      rw [restrictionEmbeddingAtRank_eq_multiplicationMatrix]
      let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
      exact (isRegularElliptic_multiplicationMatrix_of_adjoin_eq_top _ x hgenx').isRegularSemisimple
    have hxc : glCentralizer γ = glCentralizer xF ∧ glCentralizer γ' = glCentralizer x' :=
      principalShift_centralizers B h η x' (multiplicationMatrix B' y) hmat
    let eF := subgroupContinuousMulEquivOfEq hxc.1
    let eE := subgroupContinuousMulEquivOfEq hxc.2
    let := isMulRightInvariant_map eF μT
    let := isMulRightInvariant_map eE μT'
    let := eF.isHaarMeasure_map μT
    let := eE.isHaarMeasure_map μT'
    have hνx := isCompatible_of_eq hxc.1 μ μT ν hν
    have hνx' := isCompatible_of_eq hxc.2 μ' μT' ν' hν'
    have hMapx : (μT.map eF).map Subtype.val =
        (μT'.map eE).map (fun t : glCentralizer x' => ρ t.val) := by
      have hmF : Measurable eF := eF.continuous.measurable
      have hmE : Measurable eE := eE.continuous.measurable
      have hmρ : Measurable (fun t : glCentralizer x' => ρ t.val) :=
        ((continuous_restrictionEmbeddingAtRank F EP h B).comp continuous_subtype_val).measurable
      rw [Measure.map_map measurable_subtype_coe hmF, Measure.map_map hmρ hmE]
      exact hMap
    obtain ⟨e, s, k, he, _, _, hes, hcop, ha'⟩ :=
      exists_cyclicGermParameters_of_valuation_lt_one EP K B' x hx
    have hEF : e * (r * s) = n + 1 := by rw [mul_left_comm, hes, Nat.mul_comm]; exact h.symm
    have hEE : e * (1 * s) = m + 1 := by rw [one_mul, hes]
    obtain ⟨c, hc⟩ := exists_cyclicGermScalingUnit F k
    obtain ⟨c', hc'⟩ := exists_cyclicGermScalingUnit EP k
    obtain ⟨gx, gx', hgx, hgx'⟩ := cyclicInductionGermExistence F EP K hu κ hκ hker hmpos h he
      hEF hEE B B' τ hτ x hxreg k hcop ha' hπ hπE c c' hc hc' μ μ' hμ hμ'
      (μT.map eF) (μT'.map eE) _ _ hνx hνx'
    have hcmp : ∀ β, inductionTransferFactor B κ τ a x' * gx β = gx' β := by
      refine cyclicInductionGermReduction F K E hu κ hκ hker x hgenx' ?_ hp h B B' hB hB' τ hτ
        a ha heig hxreg k he hEF hEE hcop ha' hπ hπE c c' hc hc' μ μ' hμ hμ'
        (μT.map eF) (μT'.map eE) hMapx _ _ hνx hνx' gx gx' hgx hgx'
      intro δ w hδ hw
      let D := F.Carrier⟮(δ : A)⟯
      have hD : Module.finrank F.Carrier D ≠ 1 := fun hd =>
        hnon δ w hδ hw (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp hd)
      have hl : Module.finrank D A < j := by
        rw [← hdim, ← Module.finrank_mul_finrank F.Carrier D A]
        exact lt_mul_of_one_lt_left Module.finrank_pos
          (lt_of_le_of_ne Module.finrank_pos hD.symm)
      have hqD := Module.finrank_div_finrank_cancel_left_of_nontrivial (Padic p) D A
      intro alg tower fin
      exact @ih _ hl (hl.trans hj) (intermediatePadicField F K D)
        hqD alg tower fin
    let : MeasurableSpace F.Carrier := borel F.Carrier
    let : BorelSpace F.Carrier := ⟨rfl⟩
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    obtain ⟨μF, hhaarF, hμF⟩ := exists_cyclicGermAddHaar F
    obtain ⟨μE, hhaarE, hμE⟩ := exists_cyclicGermAddHaar EP
    have hη' : valuation E (algebraMap F.Carrier E (η : F.Carrier) - 1) < 1 := by
      simpa only [map_sub, map_one] using (padicAlgebraMap_valuation_lt_one_iff F EP _).mpr hη
    have hdet := valuation_det_multiplicationMatrix_of_unit EP K B' y
      (by rw [hy]; exact Valuation.map_one_add_of_lt (valuation A) hx)
    have hcop' := Int.isCoprime_iff_gcd_eq_one.mpr ((Int.gcd_comm (k : ℤ) (e : ℤ)).trans hcop)
    exact cyclicInductionPrincipalGermStep F EP hu h hEF hEE he B τ hτ κ hker a ha heig hπ hπE
      μF μE hμF hμE μ μ' hμ hμ' η hη hη' x' (multiplicationMatrix B' y) hmat hdet
      ((isRegularSemisimple_restrictionEmbeddingAtRank B h x').mp hxreg) ν ν' hxc.1 hxc.2 k hcop'
      c c' hc hc' (by rw [Nat.cast_mul]; exact ha') g g' gx gx' hg hg' hgx hgx' hcmp

end Instances

theorem cyclicInductionPrincipalGerms : CyclicInductionPrincipalGermsStatement.{v} F K := by
  intro _ _ _ hp
  have hq := Module.finrank_div_finrank_cancel_left_of_nontrivial (Padic p) F.Carrier K.Carrier
  intro alg tower fin
  exact @principalByRank p _ K _ hp F hq alg tower fin

end Langlands.BaseChange
