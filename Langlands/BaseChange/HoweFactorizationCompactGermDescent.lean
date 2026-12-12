import Langlands.BaseChange.HoweFactorizationCompactGermRecurrence
import Langlands.BaseChange.HoweFactorizationRecurrenceMeasures

/-! # Compact germ descent with compatible lower measures -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko GeneralLinear HarmonicAnalysis JacquetLanglands LocalClassField MeasureTheory
  MvPolynomial QuotientIntegration SubfieldCommutantGroup TraceFormula Unramified ValuativeRel
open BushnellKutzko.SplitTypeJacquet IntermediateField
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem exists_padic_addHaar_integers {p : ℕ} [Fact p.Prime] (F : PadicField p)
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] :
    ∃ (μ : Measure F.Carrier) (_ : μ.IsAddHaarMeasure),
      μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1 := by
  let T := F.canonicalTopologicalData
  let : T2Space F.Carrier := T.fieldT2
  let S : TopologicalSpace.PositiveCompacts F.Carrier :=
    { carrier := 𝒪[F.Carrier]
      isCompact' := T.isCompact_integers
      interior_nonempty' := by
        rw [(Valuation.isOpen_integer (v := valuation F.Carrier)).interior_eq]
        exact ⟨0, Subring.zero_mem _⟩ }
  refine ⟨Measure.addHaarMeasure S, inferInstance, ?_⟩
  change ((Measure.addHaarMeasure S) (S : Set F.Carrier)).toReal = 1
  rw [Measure.addHaarMeasure_self, ENNReal.toReal_one]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) L K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) : PadicField p :=
  ⟨L⟩

private local instance (L : IntermediateField F.Carrier K.Carrier) : TopologicalSpace L :=
  (intermediatePadicField F K L).canonicalTopologicalData.topology

private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel

private local instance (L : IntermediateField F.Carrier K.Carrier) : IsNonarchimedeanLocalField L :=
  (intermediatePadicField F K L).canonicalTopologicalData.localField

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (IntermediateField.inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower D ↥(E ⊔ D) K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥(E ⊔ D) := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional D ↥(E ⊔ D) := FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

private theorem finrank_compositum_pos (E D : IntermediateField F.Carrier K.Carrier) :
    0 < Module.finrank D ↥(E ⊔ D) := by
  let : Module.IsTorsionFree D ↥(E ⊔ D) := DivisionSemiring.to_moduleIsTorsionFree
  exact Module.finrank_pos

/-- The signed Adams descent with the lower measures chosen from the upper
centralizer Haar measure and the standard maximal compact subgroup. -/
def HoweFactorizationCompactGermDescentStatement : Prop :=
  ∀ [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle), Continuous κ →
    ∀ (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
      {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
      (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    n + 1 < p →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let DP := intermediatePadicField F K D
    let δ₀ := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let δD : Dˣ := Units.mk0 δ₀ (fun h => δ.ne_zero (congrArg Subtype.val h))
    let yK := subfieldIntegerUnits K.Carrier y
    let M := E ⊔ D
    let e := subfieldRamificationIndex F.Carrier D
    let f := subfieldResidueDegree F.Carrier D
    let r := Module.finrank F.Carrier E
    let m := Module.finrank E K.Carrier
    let r' := Module.finrank D ↥M
    let m' := Module.finrank ↥M K.Carrier
    let f' := f / Nat.gcd r f
    let s := m / e
    let d := DP.canonicalTopologicalData.ord δ₀
    let κ' := κ.comp (normUnits F.Carrier D)
    IsMinimalOver F.Carrier D δ₀ →
    F.Carrier⟮((δ : K.Carrier) * (yK : K.Carrier))⟯ = ⊤ →
    ∃ (hN : e * (r * s) = n + 1) (b₁ : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
      (∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b₁ x j ∈ 𝒪[F.Carrier]) ∧
      ((∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans b₁)) ∈ Kint F.Carrier n) ∧
      let V := Fin (n + 1) → F.Carrier
      let : Module D V := b₁.symm.toAddEquiv.module D
      let : IsScalarTower F.Carrier D V := b₁.symm.isScalarTower D
      let C := subfieldCommutant F.Carrier D (n + 1)
      let G := GeneralLinear (n + 1) F.Carrier
      let t := Module.finrank D V
      let H := GeneralLinear t D
      letI : MeasurableSpace G := heckeGeneralLinearMeasurable F (n + 1)
      letI : BorelSpace G := heckeGeneralLinearBorel F (n + 1)
      letI : MeasurableSpace H := heckeGeneralLinearMeasurable DP t
      letI : BorelSpace H := heckeGeneralLinearBorel DP t
      let γ := Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj b₁ (subfieldUnits F.Carrier K.Carrier K.Carrier
          (Units.map (algebraMap D K.Carrier).toMonoidHom δD * yK)))
      let T := glCentralizer γ
      let bD : V ≃ₗ[D] K.Carrier := b₁.symm.toAddEquiv.linearEquiv D
      ∀ (B : Module.Basis (Fin r') D ↥M) (B' : Module.Basis (Fin m') ↥M K.Carrier),
        (∀ x : ↥M, x ∈ 𝒪[↥M] ↔ ∀ i, B.repr x i ∈ 𝒪[D]) →
        (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, B'.repr x i ∈ 𝒪[↥M]) →
        ∃ ht : t = m' * r',
          let hN' : 1 * (r' * m') = t := by simpa only [one_mul, Nat.mul_comm] using ht.symm
          let B₀ := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
          let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
          let z₀ := restrictionEmbeddingAtRank B ht (multiplicationMatrix B' yK)
          let T₀ := glCentralizer z₀
          IsRegularElliptic z₀ ∧
          (IsRegularSemisimple γ →
            ∀ (μ : Measure G) [μ.IsHaarMeasure]
              (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
            μ (standardMaximalCompact F.Carrier (n + 1)) = 1 →
            ∀ (ν : Measure (LeftQuotient T)), IsCompatible T μ μT ν →
            (∀ x ∈ T, (κ.comp (determinant (n := n + 1))) x = 1) →
            ∀ {π' : 𝒪[D]} (hπ' : Irreducible π') (c : F.Carrierˣ),
            F.canonicalTopologicalData.ord (c : F.Carrier) = -d →
            let hb : 0 < e := Nat.pos_of_mul_pos_right (show 0 < e * (r * s) from hN ▸ Nat.succ_pos n)
            ∃ (μ' : Measure H) (_ : μ'.IsHaarMeasure) (_ : μ'.IsMulRightInvariant)
              (μT₀ : Measure T₀) (_ : μT₀.IsHaarMeasure) (_ : μT₀.IsMulRightInvariant)
              (ν₀ : Measure (LeftQuotient T₀)),
              μ' (standardMaximalCompact D t) = 1 ∧
              IsCompatible T₀ μ' μT₀ ν₀ ∧
              μT.map Subtype.val = μT₀.map (fun x : T₀ => ((θ₀.symm x.val : C) : G)) ∧
              ∃ (germs : s.Partition → ℂ) (germs' : m'.Partition → ℂ),
                IsCyclicCompactGermExpansion.{u,v} F hN Module.finrank_pos hb hπ κ μ γ ν d c germs ∧
                IsCyclicCompactGermExpansion.{v,v} DP hN' (finrank_compositum_pos F K E D)
                  Nat.one_pos hπ' κ' μ' z₀ ν₀ 0 1 germs' ∧
                ∀ N, (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) * d - d * s) •
                  howeGermPolynomial (σ := Fin N) germs = expand f' (howeGermPolynomial germs'))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationCompactGermDescent :
    HoweFactorizationCompactGermDescentStatement.{u,v} F K := by
  intro _ _ E _ κ hκ δ y π hπ n b he hker hy hp D DP δ₀ δD yK M e f r m r' m' f' s d κ' hmin hgen
  obtain ⟨hN, b₁, hb₁, hchange, hFixed⟩ :=
    howeFactorizationCompactGermRecurrence p F K E κ hκ δ y π hπ n b he hker hy hp hmin hgen
  refine ⟨hN, b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G t H γ T bD B B' hB hB'
  obtain ⟨ht, hreg, hexp⟩ := hFixed B B' hB hB'
  refine ⟨ht, ?_⟩
  intro hN' B₀ θ₀ z₀ T₀
  refine ⟨hreg, ?_⟩
  intro hγ μ _ μT _ _ hμ ν hν hω π' hπ' c hc hb
  let : MeasurableSpace G := heckeGeneralLinearMeasurable F (n + 1)
  let : BorelSpace G := heckeGeneralLinearBorel F (n + 1)
  let : MeasurableSpace H := heckeGeneralLinearMeasurable DP t
  let : BorelSpace H := heckeGeneralLinearBorel DP t
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  obtain ⟨μF, hμF, hOF⟩ := exists_padic_addHaar_integers F
  obtain ⟨μD, hμD, hOD⟩ := exists_padic_addHaar_integers DP
  obtain ⟨μ', hμ', hRight, μT₀, hμT₀, hRight₀, ν₀, hK, hν₀, hmap⟩ :=
    howeFactorizationRecurrenceMeasures p F DP M K.Carrier (n + 1) t r' m' ht b₁ B B'
      δD yK hγ μT
  exact ⟨μ', hμ', hRight, μT₀, hμT₀, hRight₀, ν₀, hK, hν₀, hmap,
    hexp hγ μF μD hOF hOD μ μ' μT μT₀ hμ hK hmap ν ν₀ hν hν₀ hω hπ' c hc⟩

end Langlands.BaseChange
