import Langlands.BaseChange.CyclicInductionEigenunit
import Langlands.BaseChange.HoweFactorizationMatchedCompactGermDescent
import Langlands.BaseChange.HoweFactorizationNormCharacter
import Langlands.BaseChange.HoweFactorizationTransfer
import Langlands.BaseChange.HoweGermDescentComparison

/-! # The minimal-factor step of cyclic-induction germ comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField JacquetLanglands LocalClassField MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem exists_lowerCyclicGenerator {p : ℕ} [Fact p.Prime] (F E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier] [IsGalois F.Carrier E.Carrier]
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex) :
    ∃ σ : Gal(E.Carrier/F.Carrier), IsCyclicAlgebra σ (Module.finrank F.Carrier E.Carrier) := by
  let := E.canonicalTopologicalData.finite_residueField
  let : IsCyclic Gal(E.Carrier/F.Carrier) :=
    isCyclic_of_injective (canonicalResidueAut F E) (canonicalResidueAut_injective F E he.symm)
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_generator (α := Gal(E.Carrier/F.Carrier))
  refine ⟨σ, inferInstance, rfl, inferInstance, ?_, ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank]
  · intro x hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F.Carrier) (E := E.Carrier) x).mpr
    intro τ
    have hσx : σ ∈ MulAction.stabilizer Gal(E.Carrier/F.Carrier) x := hx
    exact (Subgroup.zpowers_le.mpr hσx) (hgen τ)

section Fields

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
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

private local instance (E : IntermediateField L A) (Q : IntermediateField E A) :
    Algebra (Padic p) Q := inferInstanceAs (Algebra (Padic p) (Q.restrictScalars L))

private local instance (E : IntermediateField L A) (Q : IntermediateField E A) :
    IsScalarTower (Padic p) E Q := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E : IntermediateField L A) (Q : IntermediateField E A) :
    FiniteDimensional (Padic p) Q := FiniteDimensional.trans (Padic p) E Q

private abbrev relativePadicField (E : IntermediateField L A) (Q : IntermediateField E A) :
    PadicField p := ⟨Q⟩

private local instance (E D : IntermediateField L A) : Algebra D ↥(E ⊔ D) := (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField L A) : IsScalarTower D ↥(E ⊔ D) A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField L A) : IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField L A) : FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

/-- In a simultaneous minimal factorization of a primitive element, comparison
of the lower slope-zero coefficients implies comparison of the upper
coefficients with the corresponding transfer factor. -/
def CyclicInductionMinimalGermStepStatement : Prop :=
  ∀ (E : IntermediateField L A) [IsGalois L E],
    let EP := intermediatePadicField F K E
    F.canonicalTopologicalData.ramificationIndex = EP.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : Lˣ →* Circle), Continuous κ → κ.ker = normSubgroup L E →
    ∀ (δ : Aˣ) (y : (subfieldIntegers L A)ˣ) (y' : (subfieldIntegers E A)ˣ),
    (y : subfieldIntegers L A) - 1 ∈ subfieldMaximalIdeal L A →
    (y' : subfieldIntegers E A) - 1 ∈ subfieldMaximalIdeal E A →
    let yK := subfieldIntegerUnits A y
    let γK := δ * yK
    subfieldIntegerUnits A y' = yK →
    L⟮(γK : A)⟯ = ⊤ →
    ∀ (N : ℕ) (c₀ : L), IsUnit (N : 𝒪[L]) → (δ : A) ^ N = algebraMap L A c₀ →
    let D := L⟮(δ : A)⟯
    let M := E ⊔ D
    let Q := E⟮(δ : A)⟯
    let DP := intermediatePadicField F K D
    let MP := intermediatePadicField F K M
    let QP := relativePadicField F K E Q
    let e := subfieldRamificationIndex L D
    let d := DP.canonicalTopologicalData.ord (AdjoinSimple.gen L (δ : A))
    let r := Module.finrank L E
    let s := Module.finrank E A / e
    let l := Module.finrank M A
    let r' := Module.finrank D M
    let κ' := κ.comp (normUnits L D)
    IsMinimalOver L D (AdjoinSimple.gen L (δ : A)) →
    IsMinimalOver E Q (AdjoinSimple.gen E (δ : A)) →
    subfieldRamificationIndex E Q = e →
    QP.canonicalTopologicalData.ord (AdjoinSimple.gen E (δ : A)) = d →
    ∀ {n m : ℕ}, n + 1 < p →
    ∀ (h : n + 1 = (m + 1) * r) (hF : e * (r * s) = n + 1) (hE : e * (1 * s) = m + 1)
      (BFE : Module.Basis (Fin r) L E) (BE : Module.Basis (Fin (m + 1)) E A),
    (∀ x : E, x ∈ 𝒪[E] ↔ ∀ i, BFE.repr x i ∈ 𝒪[L]) →
    (∀ x : A, x ∈ 𝒪[A] ↔ ∀ i, BE.repr x i ∈ 𝒪[E]) →
    ∀ (σ : Gal(E/L)), IsCyclicAlgebra σ r →
    ∀ (e₀ : E), LocalField.residueNormalizedAbsoluteValue E e₀ = 1 →
    σ e₀ = (-1) ^ ((m + 1) * (r - 1)) * e₀ →
    let γ' := multiplicationMatrix BE γK
    let ρ := restrictionEmbeddingAtRank BFE h
    let γ := ρ γ'
    let he : 0 < e := Nat.pos_of_mul_pos_right
      (show 0 < e * (r * s) by rw [hF]; exact Nat.succ_pos n)
    IsRegularSemisimple γ →
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {πE : 𝒪[E]} (hπE : Irreducible πE)
      (c : Lˣ) (cE : Eˣ),
    F.canonicalTopologicalData.ord (c : L) = -d →
    EP.canonicalTopologicalData.ord (cE : E) = -d →
    ∀ (μF : Measure (GeneralLinear (n + 1) L)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear (m + 1) E)) [μE.IsHaarMeasure],
    μF (standardMaximalCompact L (n + 1)) = 1 →
    μE (standardMaximalCompact E (m + 1)) = 1 →
    ∀ (μTF : Measure (glCentralizer γ)) [μTF.IsHaarMeasure] [μTF.IsMulRightInvariant]
      (μTE : Measure (glCentralizer γ')) [μTE.IsHaarMeasure] [μTE.IsMulRightInvariant],
    μTF.map Subtype.val = μTE.map (fun x : glCentralizer γ' => ρ x.val) →
    ∀ (νF : Measure (LeftQuotient (glCentralizer γ))) (νE : Measure (LeftQuotient (glCentralizer γ'))),
    IsCompatible (glCentralizer γ) μF μTF νF →
    IsCompatible (glCentralizer γ') μE μTE νE →
    ∀ (gF gE : s.Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,v} F hF Module.finrank_pos he hπ κ μF γ νF d c gF →
    IsCyclicCompactGermExpansion.{v,v} EP hE Nat.one_pos he hπE 1 μE γ' νE d cE gE →
    (∀ (B : Module.Basis (Fin r') D M) (B' : Module.Basis (Fin l) M A),
      (∀ a : M, a ∈ 𝒪[M] ↔ ∀ i, B.repr a i ∈ 𝒪[D]) →
      (∀ a : A, a ∈ 𝒪[A] ↔ ∀ i, B'.repr a i ∈ 𝒪[M]) →
      ∀ (τ : Gal(M/D)), IsCyclicAlgebra τ r' →
      ∀ (e₀' : M), LocalField.residueNormalizedAbsoluteValue M e₀' = 1 →
      τ e₀' = (-1) ^ (l * (r' - 1)) * e₀' →
      let x := multiplicationMatrix B' yK
      let t := l * r'
      let ρ' := restrictionEmbeddingAtRank B (rfl : t = l * r')
      let xD := ρ' x
      let hD : 1 * (r' * l) = t := by rw [one_mul, Nat.mul_comm]
      let hM : 1 * (1 * l) = l := by simp only [one_mul]
      letI : Module.IsTorsionFree D M := DivisionSemiring.to_moduleIsTorsionFree
      IsRegularElliptic xD →
      ∀ {πD : 𝒪[D]} (hπD : Irreducible πD) {πM : 𝒪[M]} (hπM : Irreducible πM)
        (μD : Measure (GeneralLinear t D)) [μD.IsHaarMeasure]
        (μM : Measure (GeneralLinear l M)) [μM.IsHaarMeasure],
      μD (standardMaximalCompact D t) = 1 → μM (standardMaximalCompact M l) = 1 →
      ∀ (μTD : Measure (glCentralizer xD)) [μTD.IsHaarMeasure] [μTD.IsMulRightInvariant]
        (μTM : Measure (glCentralizer x)) [μTM.IsHaarMeasure] [μTM.IsMulRightInvariant],
      μTD.map Subtype.val = μTM.map (fun z : glCentralizer x => ρ' z.val) →
      ∀ (νD : Measure (LeftQuotient (glCentralizer xD))) (νM : Measure (LeftQuotient (glCentralizer x))),
      IsCompatible (glCentralizer xD) μD μTD νD → IsCompatible (glCentralizer x) μM μTM νM →
      ∀ (gD gM : l.Partition → ℂ),
      IsCyclicCompactGermExpansion.{v,v} DP hD Module.finrank_pos Nat.one_pos hπD κ' μD xD νD 0 1 gD →
      IsCyclicCompactGermExpansion.{v,v} MP hM Nat.one_pos Nat.one_pos hπM 1 μM x νM 0 1 gM →
      ∀ β, inductionTransferFactor B κ' τ e₀' x * gD β = gM β) →
    ∀ β, inductionTransferFactor BFE κ σ e₀ γ' * gF β = gE β

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem cyclicInductionMinimalGermStep : CyclicInductionMinimalGermStepStatement.{u,v} F K := by
  intro E _ EP hu κ hκ hker δ y y' hy hy' yK γK hyK hgen N c₀ hN hδ
    D M Q DP MP QP e d r s l r' κ' hmin hminE heE hdE
    n m hp h hF hE BFE BE hBFE hBE σ hσ e₀ he₀ heig γ' ρ γ he hreg
    π hπ πE hπE c cE hc hcE μF _ μE _ hμF hμE μTF _ _ μTE _ _ hUpper νF νE hνF hνE
    gF gE hgF hgE lower
  let : Module.IsTorsionFree D M := DivisionSemiring.to_moduleIsTorsionFree
  let : IsGalois D M := howeCompositum_isGalois E D
  have hram : DP.canonicalTopologicalData.ramificationIndex =
      MP.canonicalTopologicalData.ramificationIndex := howeCompositum_ramificationIndex_eq F K E D hu
  have hker' : κ'.ker = normSubgroup D M := howeFactorizationNormCharacter p F K E D κ hu hker
  obtain ⟨τ, hτ⟩ := exists_lowerCyclicGenerator DP MP hram
  obtain ⟨e₀', he₀', heig'⟩ := cyclicInductionEigenunit p DP MP hram r' l τ hτ
  obtain ⟨B, hB⟩ := PadicField.TopologicalData.exists_integralBasis
    DP.canonicalTopologicalData MP.canonicalTopologicalData
  obtain ⟨πD, hπD⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D]
  obtain ⟨πM, hπM⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[M]
  obtain ⟨B', hB', hreg', μD, hμDHaar, μM, hμMHaar, μTD, hμTDHaar, hμTDright,
    μTM, hμTMHaar, hμTMright, νD, νM, hμD, hμM, hνD, hνM, hMap,
    gD, gM, hgD, hgM, hpoly⟩ :=
    howeFactorizationMatchedCompactGermDescent F K E hu κ hκ hker δ y y' hy hy' hyK hgen
      hmin hminE heE hdE hp h hF hE BFE BE B hBFE hBE hB hreg hπ hπE hπD hπM
      c cE hc hcE μF μE hμF hμE μTF μTE hUpper νF νE hνF hνE gF gE hgF hgE
  have hLow := lower B B' hB hB' τ hτ e₀' he₀' heig' hreg' hπD hπM μD μM hμD hμM
    μTD μTM hMap νD νM hνD hνM gD gM hgD hgM
  have hregD : IsRegularSemisimple (restrictionEmbedding B l (multiplicationMatrix B' yK)) :=
    (isRegularSemisimple_restrictionEmbeddingAtRank B rfl _).mp hreg'.isRegularSemisimple
  have hΔ := howeFactorizationTransfer p F K E γK δ y N c₀ hu hy rfl hgen hN hδ
    r (m + 1) r' l BFE BE B B' σ τ hσ hτ κ κ' hker hker' e₀ e₀' he₀ he₀' heig heig'
    ((isRegularSemisimple_restrictionEmbeddingAtRank BFE h γ').mp hreg) hregD
  obtain ⟨hPolyF, hPolyE⟩ := hpoly s
  exact howeGermDescentComparison s s l (m + 1) r _ d (d * s) le_rfl gF gE gD gM _ _
    hΔ hLow hPolyF hPolyE

#check CyclicInductionMinimalGermStepStatement.{u,v}

end Fields

end Langlands.BaseChange
