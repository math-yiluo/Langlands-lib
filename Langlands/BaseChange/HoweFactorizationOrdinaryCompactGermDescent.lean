import Langlands.BaseChange.HoweFactorizationCompactGermDescent
import Langlands.BaseChange.HoweFactorizationTrivialExtension

/-! # Ordinary compact germ descent with compatible lower measures -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet IntermediateField JacquetLanglands
  MeasureTheory MvPolynomial QuotientIntegration
  SubfieldCommutantGroup TraceFormula Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem compactGermExpansion_of_rank_one {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n s r b : ℕ} (hr : r = 1) (hN : b * (r * s) = n) (hN₁ : b * (1 * s) = n)
    (hr₀ : 0 < r) (hb : 0 < b) {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (γ : GeneralLinear n F.Carrier) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (a : ℤ) (c : F.Carrierˣ) (g : s.Partition → ℂ) :
    IsCyclicCompactGermExpansion.{u,v} F hN hr₀ hb hπ 1 μ γ ν a c g →
      IsCyclicCompactGermExpansion.{u,v} F hN₁ Nat.one_pos hb hπ 1 μ γ ν a c g := by
  subst r
  exact id

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

local notation "B" => F.Carrier
local notation "A" => K.Carrier

private local instance (L : IntermediateField B A) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) B L

private local instance (L : IntermediateField B A) :
    IsScalarTower (Padic p) L A := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField B A) : PadicField p := ⟨L⟩

private local instance (L : IntermediateField B A) : TopologicalSpace L :=
  (intermediatePadicField F K L).canonicalTopologicalData.topology

private local instance (L : IntermediateField B A) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel

private local instance (L : IntermediateField B A) : IsNonarchimedeanLocalField L :=
  (intermediatePadicField F K L).canonicalTopologicalData.localField

private local instance (E D : IntermediateField B A) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField B A) :
    IsScalarTower D ↥(E ⊔ D) A := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The ordinary compact germ descent with its lower Haar measures chosen
from the upper centralizer measure. The Adams exponent is the residue
degree of the simple lower field. -/
def HoweFactorizationOrdinaryCompactGermDescentStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (π : 𝒪[F.Carrier]) (hπ : Irreducible π)
    (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    n + 1 < p →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let DP := intermediatePadicField F K D
    let δ₀ := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let δD : Dˣ := Units.mk0 δ₀ (fun h => δ.ne_zero (congrArg Subtype.val h))
    let yK := subfieldIntegerUnits K.Carrier y
    let M := (⊥ : IntermediateField F.Carrier K.Carrier) ⊔ D
    let e := subfieldRamificationIndex F.Carrier D
    let f := subfieldResidueDegree F.Carrier D
    let m' := Module.finrank M K.Carrier
    let s := Module.finrank (⊥ : IntermediateField F.Carrier K.Carrier) K.Carrier / e
    let d := DP.canonicalTopologicalData.ord δ₀
    IsMinimalOver F.Carrier D δ₀ →
    F.Carrier⟮((δ : K.Carrier) * (yK : K.Carrier))⟯ = ⊤ →
    ∃ (hN : e * (1 * s) = n + 1) (b₁ : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
      (∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b₁ x j ∈ 𝒪[F.Carrier]) ∧
      ((∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans b₁)) ∈ Kint F.Carrier n) ∧
      let V := Fin (n + 1) → F.Carrier
      let : Module D V := b₁.symm.toAddEquiv.module D
      let : IsScalarTower F.Carrier D V := b₁.symm.isScalarTower D
      let C := subfieldCommutant F.Carrier D (n + 1)
      let G := GeneralLinear (n + 1) F.Carrier
      letI : MeasurableSpace G := heckeGeneralLinearMeasurable F (n + 1)
      letI : BorelSpace G := heckeGeneralLinearBorel F (n + 1)
      let γ := Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj b₁ (subfieldUnits F.Carrier K.Carrier K.Carrier
          (Units.map (algebraMap D K.Carrier).toMonoidHom δD * yK)))
      let T := glCentralizer γ
      let bD : V ≃ₗ[D] K.Carrier := b₁.symm.toAddEquiv.linearEquiv D
      ∀ (B' : Module.Basis (Fin m') M K.Carrier),
        (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, B'.repr x i ∈ 𝒪[M]) →
        let ht : m' = m' * Module.finrank D M := by rw [howeBottomCompositum_finrank D, mul_one]
        let descent (t : ℕ) (ht' : t = m' * Module.finrank D M) : Prop :=
          let H := GeneralLinear t D
          letI : MeasurableSpace H := heckeGeneralLinearMeasurable DP t
          letI : BorelSpace H := heckeGeneralLinearBorel DP t
          let hN' : 1 * (1 * m') = t := by simpa only [one_mul] using ht.trans ht'.symm
          let B₀ := ((restrictionTowerBasis (howeBottomCompositumBasis D) B').map bD.symm).reindex
            (finCongr ht').symm
          let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
          let z₀ := restrictionEmbeddingAtRank (howeBottomCompositumBasis D) ht'
            (multiplicationMatrix B' yK)
          let T₀ := glCentralizer z₀
          IsRegularElliptic z₀ ∧
          (IsRegularSemisimple γ →
            ∀ (μ : Measure G) [μ.IsHaarMeasure]
              (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
            μ (standardMaximalCompact F.Carrier (n + 1)) = 1 →
            ∀ (ν : Measure (LeftQuotient T)), IsCompatible T μ μT ν →
            ∀ {π' : 𝒪[D]} (hπ' : Irreducible π') (c : F.Carrierˣ),
            F.canonicalTopologicalData.ord (c : F.Carrier) = -d →
            let hb : 0 < e := Nat.pos_of_mul_pos_right (show 0 < e * (1 * s) from hN ▸ Nat.succ_pos n)
            ∃ (μ' : Measure H) (_ : μ'.IsHaarMeasure) (_ : μ'.IsMulRightInvariant)
              (μT₀ : Measure T₀) (_ : μT₀.IsHaarMeasure) (_ : μT₀.IsMulRightInvariant)
              (ν₀ : Measure (LeftQuotient T₀)),
              μ' (standardMaximalCompact D t) = 1 ∧
              IsCompatible T₀ μ' μT₀ ν₀ ∧
              μT.map Subtype.val = μT₀.map (fun x : T₀ => ((θ₀.symm x.val : C) : G)) ∧
              ∃ (germs : s.Partition → ℂ) (germs' : m'.Partition → ℂ),
                IsCyclicCompactGermExpansion.{u,v} F hN Nat.one_pos hb hπ 1 μ γ ν d c germs ∧
                IsCyclicCompactGermExpansion.{v,v} DP hN' Nat.one_pos
                  Nat.one_pos hπ' 1 μ' z₀ ν₀ 0 1 germs' ∧
                ∀ N, (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) * d - d * s) •
                  howeGermPolynomial (σ := Fin N) germs = expand f (howeGermPolynomial germs'))
        descent m' ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationOrdinaryCompactGermDescent :
    HoweFactorizationOrdinaryCompactGermDescentStatement.{u,v} := by
  intro p _ F K _ _ _ _ _ δ y π hπ n b hy hp D DP δ₀ δD yK M e f m' s d hmin hgen
  let E : IntermediateField F.Carrier K.Carrier := ⊥
  obtain ⟨hram, hker, hB⟩ := howeFactorizationTrivialExtension p F K
  obtain ⟨hN, b₁, hb₁, hchange, hFixed⟩ :=
    howeFactorizationCompactGermDescent F K E 1 continuous_const δ y hπ n b
      hram hker hy hp hmin hgen
  have hr : Module.finrank F.Carrier E = 1 := IntermediateField.finrank_bot
  have hN₁ : e * (1 * s) = n + 1 := by simpa only [hr] using hN
  refine ⟨hN₁, b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G γ T bD B' hB' ht descent
  obtain ⟨htw, hreg, hexp⟩ := hFixed (howeBottomCompositumBasis D) B' (hB D) hB'
  have alignRank (t : ℕ) (h : t = m' * Module.finrank D M) : descent t h → descent m' ht := by
    obtain rfl : t = m' := h.trans ht.symm
    exact id
  refine alignRank _ htw ?_
  unfold descent
  intro H hN' B₀ θ₀ z₀ T₀
  refine ⟨hreg, ?_⟩
  intro hregG μ _ μT _ _ hμ ν hν π' hπ' c hc hb
  let : MeasurableSpace G := heckeGeneralLinearMeasurable F (n + 1)
  let : BorelSpace G := heckeGeneralLinearBorel F (n + 1)
  obtain ⟨μ', hμ', hRight, μT₀, hμT₀, hRight₀, ν₀, hK, hν₀, hmap, g, g', hg, hg', hpoly⟩ :=
    hexp hregG μ μT hμ ν hν (fun _ _ => rfl) hπ' c hc
  rw [MonoidHom.one_comp] at hg'
  refine ⟨μ', hμ', hRight, μT₀, hμT₀, hRight₀, ν₀, hK, hν₀, hmap,
    g, g', compactGermExpansion_of_rank_one F hr hN hN₁ _ hb hπ μ γ ν d c g hg,
    compactGermExpansion_of_rank_one DP (howeBottomCompositum_finrank D)
      _ hN' _ Nat.one_pos hπ' μ' z₀ ν₀ 0 1 g' hg', ?_⟩
  simpa only [hr, Nat.gcd_one_left, Nat.div_one] using hpoly

#check HoweFactorizationOrdinaryCompactGermDescentStatement.{u,v}

end Langlands.BaseChange

