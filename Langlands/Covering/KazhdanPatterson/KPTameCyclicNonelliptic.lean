import Langlands.Covering.KazhdanPatterson.KPCyclicTwoBlockUnit
import Langlands.Covering.KazhdanPatterson.KPTamePrincipalMatching
import Langlands.Covering.KazhdanPatterson.KPTameIntegralRestriction
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent
import Langlands.BaseChange.CyclicInductionEllipticReduction
import Langlands.BaseChange.CyclicInductionFieldUnitMatching
import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.BaseChange.PadicCanonicalDataEquality
import Langlands.ClassFieldTheory.Local.TotalUnramifiedCompositumProof

/-! # Nonelliptic induction for cyclic unit transfer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinearGroup (integralSubgroup)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open BaseChange LocalClassField ValuativeRel JacquetLanglands CharZeroLocalField MeasureTheory
open Langlands.Unramified Langlands.RankinSelberg Langlands.ProductLeviChamber
open private charpoly_conj_units induction_twoBlock_eq_succBlockShape
  from Langlands.BaseChange.CyclicInductionEllipticReduction
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private ramificationIndex_le_of_extension
  from Langlands.ClassFieldTheory.Local.TotalUnramifiedCompositumProof

attribute [local instance] glMeasurableSpace glBorelSpace

private def unitIdentity {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {d m : ℕ}
    (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E) (e : E)
    (z : GeneralLinear m E) : Prop :=
  ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
    μG (integralSubgroup (Fin (m * d)) (valuation F).integer : Set (GeneralLinear (m * d) F)) = 1 →
    μH (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) = 1 →
    KappaMatchAt b κ σ e μG μH kpIntegralUnitFunction kpIntegralUnitFunction z

private def inductionStep (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] : Prop :=
  (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
  ∀ (d : ℕ) (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
  ∀ κ : Fˣ →* Circle, κ.ker = normSubgroup F E →
  ∀ (b : Module.Basis (Fin d) F E) (m : ℕ), 0 < m →
  (∀ k : ℕ, 0 < k → k < m → ∀ e : E, valuation E e = 1 → σ e = (-1) ^ (k * (d - 1)) * e →
    ∀ z : GeneralLinear k E, IsRegularSemisimple (restrictionEmbedding b k z) →
      unitIdentity b κ σ e z) →
  ∀ e : E, valuation E e = 1 → σ e = (-1) ^ (m * (d - 1)) * e →
  ∀ z : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m z) →
    ¬ IsRegularElliptic z → unitIdentity b κ σ e z

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{0} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

private theorem equalRamification (π : F.Carrierˣ) (hπ : IsUniformizingElement (valuation E.Carrier)
    (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom π)) :
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex := by
  let T := F.canonicalTopologicalData
  let S := E.canonicalTopologicalData
  have hu := ord_eq_one_of_isUniformizingElement hπ
  have hs : S.ord (algebraMap F.Carrier E.Carrier π) = 1 := by
    have h := FML.Padic.ord_eq_host_ord_of_ne_zero S
      (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom π).ne_zero
    exact WithTop.coe_injective (h.symm.trans hu)
  have h := ramificationIndex_mul_ord_relative_algebraMap F E T S (π : F.Carrier)
  rw [hs, mul_one] at h
  have ht : (0 : ℤ) < T.ramificationIndex := by exact_mod_cast T.ramificationIndex_pos
  have he : (0 : ℤ) < S.ramificationIndex := by exact_mod_cast S.ramificationIndex_pos
  have ho : 0 < T.ord π := by nlinarith
  have hle : (S.ramificationIndex : ℤ) ≤ T.ramificationIndex := by nlinarith
  exact le_antisymm (ramificationIndex_le_of_extension F E) (by exact_mod_cast hle)

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
private theorem unitRank {n m d : ℕ} (h : n = m * d) (b : Module.Basis (Fin d) F.Carrier E.Carrier)
    (κ : F.Carrierˣ →* Circle) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (z : GeneralLinear m E.Carrier)
    (μG : Measure (GeneralLinear n F.Carrier)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E.Carrier)) [μH.IsHaarMeasure]
    (hG : μG (integralSubgroup (Fin n) (valuation F.Carrier).integer : Set _) = 1)
    (hH : μH (integralSubgroup (Fin m) (valuation E.Carrier).integer : Set _) = 1) :
    KappaMatchAtRank F E b h κ σ e μG μH kpIntegralUnitFunction kpIntegralUnitFunction z ↔
      unitIdentity b κ σ e z := by
  subst n
  simp only [KappaMatchAtRank, restrictionEmbeddingAtRank_refl]
  constructor
  · intro hmatch νG _ νH _ hνG hνH
    rw [haar_eq_of_standardMaximalCompact νG μG hνG hG,
      haar_eq_of_standardMaximalCompact νH μH hνH hH]
    exact hmatch
  · exact fun hmatch => hmatch μG μH hG hH

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
private theorem unitRankSpherical {r s d : ℕ} (h : r + 1 = (s + 1) * d)
    (b : Module.Basis (Fin d) F.Carrier E.Carrier) (κ : F.Carrierˣ →* Circle)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier) (z : GeneralLinear (s + 1) E.Carrier) :
    KappaMatchAtRank F E b h κ σ e (sphericalHaar F r) (sphericalHaar E s)
      ⇑(1 : SphericalHeckeAlgebra F r) ⇑(1 : SphericalHeckeAlgebra E s) z ↔
      unitIdentity b κ σ e z := by
  rw [sphericalHeckeAlgebra_one_eq_indicator, sphericalHeckeAlgebra_one_eq_indicator]
  exact unitRank F E h b κ σ e z _ _
    ((coe_sphericalOpenSubgroup F r) ▸ sphericalHaar_self F r)
    ((coe_sphericalOpenSubgroup E s) ▸ sphericalHaar_self E s)

set_option maxHeartbeats 3500000 in
private theorem padicStep : inductionStep F.Carrier E.Carrier := by
  rintro ⟨π,hπ⟩ d σ hσ κ hκ bas (_ | rH) hm ih e heU heSig γ hReg hEllH
  · omega
  have he := equalRamification F E π hπ
  let rG := (rH + 1) * d - 1
  have hn : rG + 1 = (rH + 1) * d := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hσ.pos)
  have hRegH : IsRegularSemisimple γ := by
    have hs := (separable_charpoly_entrywiseAut_of_regular_restriction bas hσ γ hReg).1
      (⟨0, hσ.pos⟩ : Fin d)
    simpa only [pow_zero, entrywiseAut_one_apply] using hs
  obtain ⟨k, hk, hkr, hTwo⟩ :=
    exists_twoBlock_of_regularSemisimple_of_not_regularElliptic (Nat.succ_pos rH) γ hRegH hEllH
  let mH : Fin 2 → ℕ := ![k - 1, rH - k]
  have hH : ∑ i, (mH i + 1) = rH + 1 := by
    rw [Fin.sum_univ_two]
    simp only [mH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hSmall (i : Fin 2) : mH i < rH := by
    fin_cases i <;> simp [mH] <;> omega
  have hRep : ∃ (x : GeneralLinear (rH + 1) E.Carrier)
      (L : (twoBlock (rH + 1) k hk hkr).Levi E.Carrier),
      x⁻¹ * γ * x = (twoBlock (rH + 1) k hk hkr).leviEmbedding E.Carrier L := by
    obtain ⟨x, L, hx, _, _, _⟩ := hTwo
    exact ⟨x, L, hx⟩
  rw [induction_twoBlock_eq_succBlockShape hk hkr hH] at hRep
  obtain ⟨x, L, hx⟩ := hRep
  let mG (i : Fin 2) := (mH i + 1) * d - 1
  have hBlocks (i : Fin 2) : mG i + 1 = (mH i + 1) * d :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hσ.pos)
  have hG : ∑ i, (mG i + 1) = rG + 1 := by
    simp only [hBlocks, ← Finset.sum_mul, hH, ← hn]
  let BG := succBlockShape mG hG
  let BH := succBlockShape mH hH
  let LG := restrictionLeviComponents bas hG hH hBlocks L
  let γ' := BH.leviEmbedding E.Carrier L
  have hReg' : IsRegularSemisimple (restrictionEmbedding bas (rH + 1) γ') := by
    change IsRegularSemisimple (restrictionEmbedding bas (rH + 1)
      ((succBlockShape mH hH).leviEmbedding E.Carrier L))
    rw [← hx, map_mul, map_mul, map_inv]
    change (((restrictionEmbedding bas (rH + 1) x)⁻¹ *
      restrictionEmbedding bas (rH + 1) γ * restrictionEmbedding bas (rH + 1) x).val).charpoly.Separable
    rw [charpoly_conj_units]
    exact hReg
  have hρ : restrictionEmbeddingAtRank bas hn γ' = BG.leviEmbedding F.Carrier LG := by
    change (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
      (restrictionEmbedding bas (rH + 1) (BH.leviEmbedding E.Carrier L)) = _
    rw [restrictionEmbedding_leviEmbedding bas hG hH hn hBlocks, MulEquiv.symm_apply_apply]
  have hRegG : IsRegularSemisimple (BG.leviEmbedding F.Carrier LG) := hρ ▸
    (isRegularSemisimple_restrictionEmbeddingAtRank bas hn γ').mpr hReg'
  have hRegBlock (i : Fin 2) : IsRegularSemisimple (restrictionEmbedding bas (mH i + 1) (L i)) :=
    (isRegularSemisimple_restrictionEmbeddingAtRank bas (hBlocks i) (L i)).mp
      ((regularSemisimple_and_coprime_twoBlock_components hG LG hRegG).1 i)
  choose eBlock hBlkU hBlkSig using fun i : Fin 2 =>
    cyclicInductionEigenunit p F E he d (mH i + 1) σ hσ
  have hBlock (i : Fin 2) := (unitRankSpherical F E (hBlocks i) bas κ σ (eBlock i) (L i)).mpr
    (ih (mH i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ (hSmall i)) (eBlock i)
      (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one (hBlkU i)) (hBlkSig i)
      (L i) (hRegBlock i))
  have hMatch := kpCyclicTwoBlockUnit F E bas hG hH hn hBlocks L he σ hσ κ hκ e eBlock
    (AuxiliaryTransfer.residueNormalizedAbsoluteValue_eq_one heU) heSig hBlkU hBlkSig hReg' hBlock
  have hUnit := (unitRankSpherical F E hn bas κ σ e γ').mp hMatch
  intro μG _ μH _ hμG hμH
  apply cyclicInductionMatchingConjugation F E bas κ hκ σ e μG μH _ _ x γ hReg
  rw [hx]
  exact hUnit μG μH hμG hμH

private theorem suppliedStep (T : F.TopologicalData) (S : E.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    inductionStep F.Carrier E.Carrier := by
  rw [T.eq_of_same_padicField F.canonicalTopologicalData,
    S.eq_of_same_padicField E.canonicalTopologicalData]
  exact padicStep F E

end Padic

private theorem extensionStep {p : ℕ} [Fact p.Prime] (P : PadicField.{0} p)
    (T : P.TopologicalData) (L : Type) [Field L] [Algebra P.Carrier L]
    [FiniteDimensional P.Carrier L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (h : letI := T.topology; Continuous (algebraMap P.Carrier L)) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    inductionStep P.Carrier L := by
  let := Algebra.compHom L (algebraMap (Padic p) P.Carrier)
  let : IsScalarTower (Padic p) P.Carrier L := IsScalarTower.of_algebraMap_eq' rfl
  let := FiniteDimensional.trans (Padic p) P.Carrier L
  let Q := PadicField.ofField (p := p) L
  let S : Q.TopologicalData := LocalField.suppliedPadicExtension T L h
  exact @suppliedStep p _ P Q (inferInstance : Algebra P.Carrier L)
    (inferInstance : IsScalarTower (Padic p) P.Carrier L)
    (inferInstance : FiniteDimensional P.Carrier L) T S

/-- The nonelliptic induction step for cyclic matching of spherical units at elements
with regular semisimple restriction, in the setting of `KPTameCyclicUnit`. -/
def KPTameCyclicNonelliptic (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)],
    (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
    let d := Module.finrank F E
    1 < d → d.Coprime (residueChar F) → (primitiveRoots d F).Nonempty →
    ∀ (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
    ∀ κ : Fˣ →* Circle, κ.ker = normSubgroup F E →
    ∀ b : Module.Basis (Fin d) F E,
      (∀ w : E, valuation E w ≤ 1 ↔ ∀ i, valuation F (b.repr w i) ≤ 1) →
    ∀ m : ℕ, 0 < m →
    (∀ k : ℕ, 0 < k → k < m → ∀ e₀ : E, valuation E e₀ = 1 → σ e₀ = (-1) ^ (k * (d - 1)) * e₀ →
      ∀ z : GeneralLinear k E, IsRegularSemisimple (restrictionEmbedding b k z) →
      ∀ (μG : Measure (GeneralLinear (k * d) F)) [μG.IsHaarMeasure]
        (μH : Measure (GeneralLinear k E)) [μH.IsHaarMeasure],
        μG (integralSubgroup (Fin (k * d)) (valuation F).integer : Set (GeneralLinear (k * d) F)) = 1 →
        μH (integralSubgroup (Fin k) (valuation E).integer : Set (GeneralLinear k E)) = 1 →
        KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction z) →
    ∀ e₀ : E, valuation E e₀ = 1 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ z : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m z) →
      ¬ IsRegularElliptic z →
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      μG (integralSubgroup (Fin (m * d)) (valuation F).integer : Set (GeneralLinear (m * d) F)) = 1 →
      μH (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) = 1 →
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction z

set_option maxHeartbeats 1200000 in
theorem kpTameCyclicNonelliptic (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] : KPTameCyclicNonelliptic F := by
  intro E _ _ _ _ _ _ _ hπ d _ _ _ σ hσ κ hκ b _
  let := kpFactorModuleTopology F E
  have hc : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have step : inductionStep F E :=
    @extensionStep _ _ (padicField F) (topologicalData F) E _ (inferInstance : Algebra F E)
      (inferInstance : FiniteDimensional F E) _ _ _ hc
  exact step hπ d σ hσ κ hκ b

end Langlands.KazhdanPatterson
