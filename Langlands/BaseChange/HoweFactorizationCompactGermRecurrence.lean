import Langlands.BaseChange.AuxiliaryMatchingCore
import Langlands.BaseChange.CyclicCompactGermAtRank
import Langlands.BaseChange.CyclicGermRotationRecurrence
import Langlands.BaseChange.HoweFactorizationCompactSlopes
import Langlands.BaseChange.HoweFactorizationGermOrbitalRecurrence
import Langlands.BaseChange.HoweFactorizationLowerRegularity

/-! # The compact germ recurrence for a tame Howe factorization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables MvPolynomial
open LocalClassField
open IntermediateField SubfieldCommutantGroup SubfieldCommutantParahoric SubfieldOrbitalReduction
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 1300000 in
private theorem adams_of_compact_expansions {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : PadicField.{v} p) {n t s s' b r r' f' : ℕ}
    (hN : b * (r * s) = n + 1) (hN' : 1 * (r' * s') = t) (ht : 0 < t)
    (hr : 0 < r) (hb : 0 < b) (hr' : 0 < r') (hf' : 0 < f') (hsize : f' * s' = s)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[L.Carrier]} (hπ' : Irreducible π')
    (d : ℤ) (c : F.Carrierˣ) (hc : F.canonicalTopologicalData.ord (c : F.Carrier) = -d)
    (κ : F.Carrierˣ →* Circle) (μ : Measure (GeneralLinear (n + 1) F.Carrier)) [μ.IsHaarMeasure]
    (γ : GeneralLinear (n + 1) F.Carrier) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (κ' : L.Carrierˣ →* Circle) (μ' : Measure (GeneralLinear t L.Carrier)) [μ'.IsHaarMeasure]
    (z : GeneralLinear t L.Carrier) (ν' : Measure (LeftQuotient (glCentralizer z)))
    (germs : s.Partition → ℂ) (germs' : s'.Partition → ℂ) :
    IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ ν d c germs →
    IsCyclicCompactGermExpansion.{v,v} L hN' hr' Nat.one_pos hπ' κ' μ' z ν' 0 1 germs' →
    (∀ α : BlockShape s,
      let test := rotationCosetTest hπ
        (repeatShape (scaleShape α r (r * s) rfl hr) b (n + 1) hN) (d * (r * s : ℕ))
      let test' (α' : BlockShape s') := rotationCosetTest hπ'
        (repeatShape (scaleShape α' r' (r' * s') rfl hr') 1 t hN') 0
      ((¬ ∀ i, f' ∣ α.size i) → kappaOrbitalIntegral κ γ ν test = 0) ∧
      ((∀ i, f' ∣ α.size i) → ∃ α' : BlockShape s',
        α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
        kappaOrbitalIntegral κ γ ν test = kappaOrbitalIntegral κ' z ν' (test' α'))) →
    ∀ N, (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) * d - d * s) •
      howeGermPolynomial (σ := Fin N) germs = expand f' (howeGermPolynomial germs') := by
  classical
  cases t with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ k =>
    intro hg hg' hrec
    obtain ⟨hP, A, _, htable, hexp⟩ := hg
    obtain ⟨hP', A', _, htable', hexp'⟩ := hg'
    let TF := F.canonicalTopologicalData
    let TL := L.canonicalTopologicalData
    exact @cyclicGermRotationRecurrence.{u,v}
      F.Carrier _ TF.topology TF.valuativeRel TF.localField
      L.Carrier _ TL.topology TL.valuativeRel TL.localField
      n s b r k s' r' f' hN hN' hr hr' hf' hsize
      π hπ (ord_coe_of_irreducible F hπ) π' hπ' (ord_coe_of_irreducible L hπ') d c hc
      κ γ ν κ' z ν' germs germs' (fun β => twistedDistribution μ _ (hP β) (A β))
      (fun β => twistedDistribution μ' _ (hP' β) (A' β))
      hexp hexp' (htable germs)
      (fun α' => by
        simpa only [mul_zero, zero_mul, sub_zero, zpow_zero, one_mul] using htable' germs' α')
      hrec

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
  (inclusion le_sup_right).toAlgebra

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

/-- In the fixed coordinates of the orbital descent for a tame Howe
factorization, the compact germ expansions satisfy the signed Adams identity. -/
def HoweFactorizationCompactGermRecurrenceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle) (_hκ : Continuous κ)
    (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (π : 𝒪[F.Carrier]) (hπ : Irreducible π)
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
          ∀ [MeasurableSpace D] [BorelSpace D]
            (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
            (μD : Measure D) [μD.IsAddHaarMeasure],
          μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1 → μD.real (𝒪[D] : Set D) = 1 →
          ∀ (μ : Measure G) [μ.IsHaarMeasure] (μ' : Measure H) [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant]
            (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
            (μT₀ : Measure T₀) [μT₀.IsHaarMeasure] [μT₀.IsMulRightInvariant],
          μ (standardMaximalCompact F.Carrier (n + 1)) = 1 →
          μ' (standardMaximalCompact D t) = 1 →
          μT.map Subtype.val = μT₀.map (fun x : T₀ => ((θ₀.symm x.val : C) : G)) →
          ∀ (ν : Measure (LeftQuotient T)) (ν₀ : Measure (LeftQuotient T₀)),
          IsCompatible T μ μT ν → IsCompatible T₀ μ' μT₀ ν₀ →
          (∀ x ∈ T, (κ.comp (determinant (n := n + 1))) x = 1) →
          ∀ {π' : 𝒪[D]} (hπ' : Irreducible π') (c : F.Carrierˣ),
          F.canonicalTopologicalData.ord (c : F.Carrier) = -d →
          let hb : 0 < e := Nat.pos_of_mul_pos_right (show 0 < e * (r * s) from hN ▸ Nat.succ_pos n)
          ∃ (germs : s.Partition → ℂ) (germs' : m'.Partition → ℂ),
            IsCyclicCompactGermExpansion.{u,v} F hN Module.finrank_pos hb hπ κ μ γ ν d c germs ∧
            IsCyclicCompactGermExpansion.{v,v} DP hN' (finrank_compositum_pos F K E D)
              Nat.one_pos hπ' κ' μ' z₀ ν₀ 0 1 germs' ∧
            ∀ N, (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) * d - d * s) •
              howeGermPolynomial (σ := Fin N) germs = expand f' (howeGermPolynomial germs'))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationCompactGermRecurrence :
    HoweFactorizationCompactGermRecurrenceStatement.{u,v} := by
  classical
  intro p _ F K _ _ _ _ _ E _ κ hκ δ y π hπ n b he hker hy hp
    D DP δ₀ δD yK M e f r m r' m' f' s d κ' hmin hgen
  obtain ⟨hNorm, hcop, hf, hsize, hN, b₁, hb₁, hchange, hFixed⟩ :=
    howeFactorizationGermOrbitalRecurrence p F K E κ hκ δ y π hπ n b he hker hy hp hmin
  refine ⟨hN, b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G t H γ T bD B B' hB hB'
  obtain ⟨ht, hOrb⟩ := hFixed B B' hB hB'
  refine ⟨ht, ?_⟩
  intro hN' B₀ θ₀ z₀ T₀
  let : CharZero D := Algebra.charZero_of_charZero (Padic p) D
  let : FiniteDimensional D K.Carrier := FiniteDimensional.right F.Carrier D K.Carrier
  obtain ⟨_, hregLower⟩ := howeFactorizationLowerRegularity.{u,v,v}
    F.Carrier K.Carrier D δ yK (IntermediateField.mem_adjoin_simple_self F.Carrier _) hgen
  have hz : IsRegularElliptic z₀ := hregLower ↥M ht B B'
  refine ⟨hz, ?_⟩
  intro hγ _ _ μF _ μD _ hμF hμD μ _ μ' _ _ μT _ _ μT₀ _ _ hμ hμ' hmap ν ν₀ hν hν₀ hω π' hπ' c hc hb
  let EP := intermediatePadicField F K E
  let MP := intermediatePadicField F K M
  let : MeasurableSpace G := heckeGeneralLinearMeasurable F (n + 1)
  let : BorelSpace G := heckeGeneralLinearBorel F (n + 1)
  let : MeasurableSpace H := heckeGeneralLinearMeasurable DP t
  let : BorelSpace H := heckeGeneralLinearBorel DP t
  let : IsGalois DP.Carrier MP.Carrier := howeCompositum_isGalois E D
  let : IsModuleTopology F.Carrier D := PadicField.padicTowerModuleTopology p F DP
  have hκ' : Continuous κ' := hκ.comp ResidueRigidity.continuous_normUnits
  have he' : DP.canonicalTopologicalData.ramificationIndex = MP.canonicalTopologicalData.ramificationIndex :=
    howeCompositum_ramificationIndex_eq F K E D he
  obtain ⟨hs, hs'⟩ := howeFactorizationCompactSlopes p F K E δ y b₁ c hc
  have htz : 0 < t := by
    calc
      0 < m' * r' := Nat.mul_pos Module.finrank_pos (finrank_compositum_pos F K E D)
      _ = t := ht.symm
  have hzero : DP.canonicalTopologicalData.ord ((1 : Dˣ) : D) = -(0 : ℤ) := by
    simpa only [Units.val_one, neg_zero] using DP.canonicalTopologicalData.ord_one
  obtain ⟨germs, hg⟩ := cyclicCompactGermAtRank.{u,v} F EP he κ hκ hker
    (Nat.succ_pos n) hN hπ μF hμF μ hμ d hcop c hc γ hγ hs μT ν hν
  obtain ⟨germs', hg'⟩ := cyclicCompactGermAtRank.{v,v} DP MP he' κ' hκ' hNorm
    htz hN' hπ' μD hμD μ' hμ' 0 (by decide) 1 hzero z₀ hz.isRegularSemisimple
    (hs' ht B B') μT₀ ν₀ hν₀
  have hRec := hOrb hγ μ μ' μT μT₀ hμ hμ' hmap ν ν₀ hν hν₀ hω hπ'
  exact ⟨germs, germs', hg, hg',
    adams_of_compact_expansions F DP hN hN' htz Module.finrank_pos hb (finrank_compositum_pos F K E D)
      hf hsize hπ hπ' d c hc κ μ γ ν κ' μ' z₀ ν₀ germs germs' hg hg' hRec⟩

end Langlands.BaseChange
