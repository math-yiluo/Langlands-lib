import Langlands.BaseChange.HoweFactorizationFixedOrbitalRecurrence
import Langlands.BaseChange.HoweGermOrbitalTests

/-! # The rotation tests at a tame Howe factorization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear IntermediateField
open JacquetLanglands LocalClassField MeasureTheory QuotientIntegration RotationCosetTables
open SubfieldCommutantGroup SubfieldCommutantParahoric SubfieldOrbitalReduction
open TraceFormula Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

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
    FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

private theorem finrank_compositum_pos (E D : IntermediateField F.Carrier K.Carrier) :
    0 < Module.finrank D ↥(E ⊔ D) := by
  let : Module.IsTorsionFree D ↥(E ⊔ D) := DivisionSemiring.to_moduleIsTorsionFree
  exact Module.finrank_pos

/-- In fixed integral coordinates for a tame Howe factorization, the
determinant-weighted orbital comparison uses the upper slope rotation
and the lower zero rotation. -/
def HoweFactorizationGermOrbitalRecurrenceStatement : Prop := open Classical in
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle) (_hκ : Continuous κ)
    (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
    (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    n + 1 < p →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let δ₀ := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let δD : Dˣ := Units.mk0 δ₀ (fun h => δ.ne_zero (congrArg Subtype.val h))
    let M := E ⊔ D
    let e := subfieldRamificationIndex F.Carrier D
    let f := subfieldResidueDegree F.Carrier D
    let r := Module.finrank F.Carrier E
    let m := Module.finrank E K.Carrier
    let r' := Module.finrank D ↥M
    let m' := Module.finrank ↥M K.Carrier
    let f' := f / Nat.gcd r f
    let s := m / e
    let d := (intermediatePadicField F K D).canonicalTopologicalData.ord δ₀
    let κ' := κ.comp (normUnits F.Carrier D)
    IsMinimalOver F.Carrier D δ₀ →
    κ'.ker = normSubgroup D ↥M ∧ Int.gcd (e : ℤ) d = 1 ∧ 0 < f' ∧ f' * m' = s ∧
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
      let γ := Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj b₁ (subfieldUnits F.Carrier K.Carrier K.Carrier
          (Units.map (algebraMap D K.Carrier).toMonoidHom δD * subfieldIntegerUnits K.Carrier y)))
      let T := glCentralizer γ
      let bD : V ≃ₗ[D] K.Carrier := b₁.symm.toAddEquiv.linearEquiv D
      ∀ (c : Module.Basis (Fin r') D ↥M) (b' : Module.Basis (Fin m') ↥M K.Carrier),
        (∀ x : ↥M, x ∈ 𝒪[↥M] ↔ ∀ i, c.repr x i ∈ 𝒪[D]) →
        (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, b'.repr x i ∈ 𝒪[↥M]) →
        ∃ ht : t = m' * r',
        let B₀ := ((restrictionTowerBasis c b').map bD.symm).reindex (finCongr ht).symm
        let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
        let z₀ := restrictionEmbeddingAtRank c ht (multiplicationMatrix b' (subfieldIntegerUnits K.Carrier y))
        let T₀ := glCentralizer z₀
        IsRegularSemisimple γ →
        ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
          (μ : Measure G) [μ.IsHaarMeasure] (μ' : Measure H) [μ'.IsHaarMeasure]
          [μ'.IsMulRightInvariant]
          [MeasurableSpace T] [BorelSpace T] (μT : Measure T)
          [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
          (μT₀ : Measure T₀) [μT₀.IsHaarMeasure] [μT₀.IsMulRightInvariant],
        μ (standardMaximalCompact F.Carrier (n + 1)) = 1 →
        μ' (standardMaximalCompact D t) = 1 →
        μT.map Subtype.val = μT₀.map (fun x : T₀ => ((θ₀.symm x.val : C) : G)) →
        ∀ (ν : Measure (LeftQuotient T)) (ν₀ : Measure (LeftQuotient T₀)),
        IsCompatible T μ μT ν → IsCompatible T₀ μ' μT₀ ν₀ →
        (∀ x ∈ T, (κ.comp (determinant (n := n + 1))) x = 1) →
        ∀ {π' : 𝒪[D]} (hπ' : Irreducible π') (α : BlockShape s),
        let test := rotationCosetTest hπ
          (repeatShape (scaleShape α r (r * s) rfl Module.finrank_pos) e (n + 1) hN)
          (d * (r * s : ℕ))
        let test' (α' : BlockShape m') := rotationCosetTest hπ'
          (repeatShape (scaleShape α' r' (r' * m') rfl (finrank_compositum_pos F K E D)) 1 t
            (by simpa only [one_mul, Nat.mul_comm] using ht.symm)) 0
        ((¬ ∀ i, f' ∣ α.size i) → kappaOrbitalIntegral κ γ ν test = 0) ∧
        ((∀ i, f' ∣ α.size i) → ∃ α' : BlockShape m',
          α'.length = α.length ∧
          (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
          kappaOrbitalIntegral κ γ ν test = kappaOrbitalIntegral κ' z₀ ν₀ (test' α'))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationGermOrbitalRecurrence :
    HoweFactorizationGermOrbitalRecurrenceStatement.{u,v} := by
  classical
  intro p _ F K _ _ _ E _ κ hκ δ y π hπ n b he hκker hy hp D δ₀ δD M e f r m r' m' f' s d κ' hmin
  obtain ⟨hNorm, hN, b₁, hb₁, hchange, hFixed⟩ :=
    howeFactorizationFixedOrbitalRecurrence p F K E κ δ y π hπ n b he hκker hy hp hmin
  obtain ⟨_, _, hRank, hExp, _⟩ := howeFactorizationParahoricShapes p F K E D he
  let a := (intermediatePadicField F K E).canonicalTopologicalData.ord
    (determinant (multiplicationMatrix (Module.finBasis E K.Carrier)
      (δ * subfieldIntegerUnits K.Carrier y)) : E)
  obtain ⟨_, hDet, _, _⟩ := howeFactorizationDeterminantOrder p F K E
    (δ * subfieldIntegerUnits K.Carrier y) δ y he rfl hmin m m'
    (Module.finBasis E K.Carrier) (Module.finBasis ↥M K.Carrier)
  have hIndex : d * (r * s : ℕ) = (r : ℤ) * a := hExp a d hDet
  have hcop : Int.gcd (e : ℤ) d = 1 := by
    obtain ⟨j, hj, hjcop, _⟩ := hmin.2
    have hnonzero : δ₀ ≠ 0 := δD.ne_zero
    have hjd : d = j := WithTop.coe_injective
      ((subfieldNormalizedValuation_eq_padicOrd F (intermediatePadicField F K D) δ₀ hnonzero).symm.trans hj)
    rw [Int.gcd_def, Int.natAbs_natCast, hjd, Nat.gcd_comm]
    exact hjcop.gcd_eq_one
  have hf' : 0 < f' := by
    have hs : 0 < s := by
      have hpos : 0 < e * (r * s) := hN ▸ Nat.succ_pos n
      exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hpos)
    have hpos : 0 < f' * m' := hRank ▸ hs
    exact Nat.pos_of_mul_pos_right hpos
  refine ⟨hNorm, hcop, hf', hRank, hN, b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G t H γ T bD c b' hc hb'
  obtain ⟨ht, hfixed⟩ := hFixed c b' hc hb'
  refine ⟨ht, ?_⟩
  intro B₀ θ₀ z₀ T₀ hreg _ _ _ _ μ _ μ' _ _ _ _ μT _ _ _ μT₀ _ _
    hμ hμ' hmap ν ν₀ hν hν₀ hω π' hπ' α test test'
  let : ν.Regular := hν.regular
  have hr' : 0 < r' := finrank_compositum_pos F K E D
  have hm' : 0 < m' := Module.finrank_pos
  have htpos : 0 < t := by
    calc
      0 < m' * r' := Nat.mul_pos hm' hr'
      _ = t := ht.symm
  have hN' : 1 * (r' * m') = t := by simpa only [one_mul, Nat.mul_comm] using ht.symm
  obtain ⟨hzero, heq⟩ := hfixed hreg μ μ' μT μT₀ hmap ν ν₀ hν hν₀ hω α
  have hComparison := howeGermOrbitalTests F.Carrier D hN hN' Module.finrank_pos hr'
    htpos hπ hπ' ((r : ℤ) * a) κ hκ γ hreg ν κ' z₀ ν₀ μ hμ μ' hμ' hω α hzero heq
  rw [← hIndex] at hComparison
  exact hComparison

end Langlands.BaseChange
