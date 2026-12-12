import Langlands.BaseChange.CyclicCompactGermAdaptedCoordinates
import Langlands.BaseChange.CyclicOrdinaryCompactGermTransport
import Langlands.BaseChange.HoweFactorizationOrdinaryCompactGermDescent
import Langlands.BaseChange.HoweFactorizationOrdinaryLowerData
import Langlands.BaseChange.HoweFactorizationRecurrenceMeasureMatching
import Langlands.BaseChange.HoweFactorizationSimpleCompositum

/-! # Matched compact germ descent in a Howe factorization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear IntermediateField
  JacquetLanglands LocalClassField MeasureTheory MvPolynomial QuotientIntegration
  SubfieldCommutantGroup TraceFormula Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The measured output of a compact Adams recurrence in prescribed lower
coordinates. The field, rank and points are arguments so that their
centralizers and quotients transport with them. -/
private def HasMeasuredHoweLowerRecurrence {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (D : PadicField.{v} p)
    {n s r b t l r' : ℕ} (hN : b * (r * s) = n) (hr : 0 < r) (hb : 0 < b)
    (ht : 1 * (r' * l) = t) (hr' : 0 < r')
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[D.Carrier]} (hπ' : Irreducible π')
    (κ : F.Carrierˣ →* Circle) (κ' : D.Carrierˣ →* Circle)
    (δ : GeneralLinear n F.Carrier) (x : GeneralLinear t D.Carrier)
    (lift : GeneralLinear t D.Carrier → GeneralLinear n F.Carrier)
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (μT : Measure (glCentralizer δ)) (ν : Measure (LeftQuotient (glCentralizer δ)))
    (d : ℤ) (c : F.Carrierˣ) (f : ℕ) : Prop :=
  ∃ (μ' : Measure (GeneralLinear t D.Carrier)) (_ : μ'.IsHaarMeasure) (_ : μ'.IsMulRightInvariant)
    (μT' : Measure (glCentralizer x)) (_ : μT'.IsHaarMeasure) (_ : μT'.IsMulRightInvariant)
    (ν' : Measure (LeftQuotient (glCentralizer x))),
    μ' (standardMaximalCompact D.Carrier t) = 1 ∧
    IsCompatible (glCentralizer x) μ' μT' ν' ∧
    μT.map Subtype.val = μT'.map (fun z : glCentralizer x => lift z.val) ∧
    ∃ (g : s.Partition → ℂ) (g' : l.Partition → ℂ),
      IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ δ ν d c g ∧
      IsCyclicCompactGermExpansion.{v,v} D ht hr' Nat.one_pos hπ' κ' μ' x ν' 0 1 g' ∧
      ∀ j : ℕ, (-1 : ℂ) ^ ((n : ℤ) * d - d * s) • howeGermPolynomial (σ := Fin j) g =
        expand f (howeGermPolynomial g')

private theorem ordinaryCompactGermTransportAtPositiveRank
    {p : ℕ} [Fact p.Prime] (F E : PadicField.{v} p)
    (e : F.Carrier ≃ₐ[Padic p] E.Carrier) {n : ℕ} (hn : 0 < n)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[E.Carrier]} (hπ' : Irreducible π')
    (μ' : Measure (GeneralLinear n E.Carrier)) [μ'.IsHaarMeasure]
    (hμ' : μ' (standardMaximalCompact E.Carrier n) = 1)
    (γ : GeneralLinear n F.Carrier) (hγ : IsRegularSemisimple γ) (hs : γ ∈ compactSlopeSet n 1 1) :
    let hN : 1 * (1 * n) = n := by simp only [one_mul]
    let φ := padicMatrixFieldEquiv F E e n
    let eT := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) γ
    let η := twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) γ
    ∀ (μT' : Measure (glCentralizer (φ γ))) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant]
      (ν' : Measure (LeftQuotient (glCentralizer (φ γ)))),
      IsCompatible (glCentralizer (φ γ)) μ' μT' ν' →
      let μ := μ'.map φ.symm
      let μT := μT'.map eT.symm
      let ν := ν'.map η.symm
      letI := φ.symm.isHaarMeasure_map μ'
      letI := isMulRightInvariant_map eT.symm μT'
      μ (standardMaximalCompact F.Carrier n) = 1 ∧
      IsCompatible (glCentralizer γ) μ μT ν ∧
      ∀ g, IsCyclicCompactGermExpansion.{v,v} E hN Nat.one_pos Nat.one_pos hπ' 1 μ' (φ γ) ν' 0 1 g →
        IsCyclicCompactGermExpansion.{v,v} F hN Nat.one_pos Nat.one_pos hπ 1 μ γ ν 0 1 g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact cyclicOrdinaryCompactGermTransport.{v,v,v} p F E e (by simp only [one_mul]) hπ hπ' μ' hμ' γ hγ hs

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

private local instance (E : IntermediateField L A) (Q : IntermediateField E A) :
    IsScalarTower (Padic p) Q A := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev relativePadicField (E : IntermediateField L A) (Q : IntermediateField E A) :
    PadicField p := ⟨Q⟩

private local instance {L' : Type*} [Field L'] [Algebra L' A]
    (E D : IntermediateField L' A) : Algebra D ↥(E ⊔ D) := (inclusion le_sup_right).toAlgebra

private local instance {L' : Type*} [Field L'] [Algebra L' A]
    (E D : IntermediateField L' A) : IsScalarTower D ↥(E ⊔ D) A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField L A) : IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField L A) : FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

omit [FiniteDimensional L A] in
private theorem mem_subfieldIntegers_iff_mem_integers (x : A) :
    x ∈ subfieldIntegers L A ↔ x ∈ 𝒪[A] := by
  let e := padicSubfieldIntegerEquiv F K
  refine ⟨fun hx => (e ⟨x, hx⟩).property, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := e.surjective (⟨x, hx⟩ : 𝒪[A])
  have h : (y : A) = x := congrArg Subtype.val hy
  exact h ▸ y.property

omit [IsScalarTower (Padic p) L A] [FiniteDimensional L A] in
private theorem adjoin_simple_eq_top_over_intermediateField
    (E : IntermediateField L A) (a : A) (ha : L⟮a⟯ = ⊤) :
    E⟮a⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective L
  refine top_unique ?_
  rw [← ha]
  exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self E a)

/-- For a simultaneous minimal factorization, the twisted and ordinary Adams
descents admit compatible lower measures in the same restriction coordinates. -/
def HoweFactorizationMatchedCompactGermDescentStatement : Prop :=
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
    let f := subfieldResidueDegree L D / Nat.gcd r (subfieldResidueDegree L D)
    let l := Module.finrank M A
    let r' := Module.finrank D M
    let κ' := κ.comp (normUnits L D)
    IsMinimalOver L D (AdjoinSimple.gen L (δ : A)) →
    IsMinimalOver E Q (AdjoinSimple.gen E (δ : A)) →
    subfieldRamificationIndex E Q = e →
    QP.canonicalTopologicalData.ord (AdjoinSimple.gen E (δ : A)) = d →
    ∀ {n m : ℕ}, n + 1 < p →
    ∀ (h : n + 1 = (m + 1) * r) (hF : e * (r * s) = n + 1) (hE : e * (1 * s) = m + 1)
      (BFE : Module.Basis (Fin r) L E) (BE : Module.Basis (Fin (m + 1)) E A)
      (B : Module.Basis (Fin r') D M),
    (∀ x : E, x ∈ 𝒪[E] ↔ ∀ i, BFE.repr x i ∈ 𝒪[L]) →
    (∀ x : A, x ∈ 𝒪[A] ↔ ∀ i, BE.repr x i ∈ 𝒪[E]) →
    (∀ x : M, x ∈ 𝒪[M] ↔ ∀ i, B.repr x i ∈ 𝒪[D]) →
    let γ' := multiplicationMatrix BE γK
    let ρ := restrictionEmbeddingAtRank BFE h
    let γ := ρ γ'
    let he : 0 < e := Nat.pos_of_mul_pos_right
      (show 0 < e * (r * s) by rw [hF]; exact Nat.succ_pos n)
    IsRegularSemisimple γ →
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {πE : 𝒪[E]} (hπE : Irreducible πE)
      {πD : 𝒪[D]} (hπD : Irreducible πD) {πM : 𝒪[M]} (hπM : Irreducible πM)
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
    ∃ B' : Module.Basis (Fin l) M A,
      (∀ a : A, a ∈ 𝒪[A] ↔ ∀ i, B'.repr a i ∈ 𝒪[M]) ∧
      let x := multiplicationMatrix B' yK
      let t := l * r'
      let ρ' := restrictionEmbeddingAtRank B (rfl : t = l * r')
      let xD := ρ' x
      let hD : 1 * (r' * l) = t := by rw [one_mul, Nat.mul_comm]
      let hM : 1 * (1 * l) = l := by simp only [one_mul]
      letI : Module.IsTorsionFree D M := DivisionSemiring.to_moduleIsTorsionFree
      IsRegularElliptic xD ∧
      ∃ (μD : Measure (GeneralLinear t D)) (_ : μD.IsHaarMeasure)
        (μM : Measure (GeneralLinear l M)) (_ : μM.IsHaarMeasure)
        (μTD : Measure (glCentralizer xD)) (_ : μTD.IsHaarMeasure) (_ : μTD.IsMulRightInvariant)
        (μTM : Measure (glCentralizer x)) (_ : μTM.IsHaarMeasure) (_ : μTM.IsMulRightInvariant)
        (νD : Measure (LeftQuotient (glCentralizer xD))) (νM : Measure (LeftQuotient (glCentralizer x))),
        μD (standardMaximalCompact D t) = 1 ∧ μM (standardMaximalCompact M l) = 1 ∧
        IsCompatible (glCentralizer xD) μD μTD νD ∧ IsCompatible (glCentralizer x) μM μTM νM ∧
        μTD.map Subtype.val = μTM.map (fun z : glCentralizer x => ρ' z.val) ∧
        ∃ (gD gM : l.Partition → ℂ),
          IsCyclicCompactGermExpansion.{v,v} DP hD Module.finrank_pos Nat.one_pos
            hπD κ' μD xD νD 0 1 gD ∧
          IsCyclicCompactGermExpansion.{v,v} MP hM Nat.one_pos Nat.one_pos
            hπM 1 μM x νM 0 1 gM ∧
          ∀ j : ℕ,
            (-1 : ℂ) ^ (((r : ℤ) * (m + 1 : ℕ)) * d - d * s) •
                howeGermPolynomial (σ := Fin j) gF = expand f (howeGermPolynomial gD) ∧
            (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * d - d * s) •
                howeGermPolynomial (σ := Fin j) gE = expand f (howeGermPolynomial gM)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem howeFactorizationMatchedCompactGermDescent :
    HoweFactorizationMatchedCompactGermDescentStatement.{u,v} F K := by
  classical
  intro E _ EP hu κ hκ hker δ y y' hy hy' yK γK hyK hgen
    D M Q DP MP QP e d r s f l r' κ' hmin hminE heE hdE
    n m hp h hF hE BFE BE B hBFE hBE hB γ' ρ γ he hreg
    π hπ πE hπE πD hπD πM hπM c cE hc hcE μF _ μE _ hμF hμE
    μTF _ _ μTE _ _ hUpper νF νE hνF hνE gF gE hgF hgE
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let BF := (restrictionTowerBasis BFE BE).reindex (finCongr h).symm
  have hBF (x : A) : x ∈ 𝒪[A] ↔ ∀ j, BF.repr x j ∈ 𝒪[L] := by
    rw [restrictionTowerBasis_isIntegral BFE BE hBFE hBE x]
    simp only [BF, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    exact (finCongr h).surjective.forall
      (p := fun i => (restrictionTowerBasis BFE BE).repr x i ∈ 𝒪[L])
  have hm : Module.finrank E A = m + 1 := by simpa using Module.finrank_eq_card_basis BE
  have hlt : m + 1 < p :=
    lt_of_le_of_lt (h.symm ▸ Nat.le_mul_of_pos_right (m + 1) Module.finrank_pos) hp
  have hgenE := adjoin_simple_eq_top_over_intermediateField F K E (γK : A) hgen
  have hgenE' : E⟮(↑δ * ↑(subfieldIntegerUnits A y') : A)⟯ = ⊤ := by
    rw [hyK]
    exact hgenE
  obtain ⟨hNF, bF, _, hkF, hDescF⟩ := howeFactorizationCompactGermDescent F K E κ hκ δ y
    hπ n BF.equivFun hu hker hy hp hmin hgen
  obtain ⟨hNE, bE, _, _, hDescE⟩ := howeFactorizationOrdinaryCompactGermDescent
    p EP K δ y' πE hπE m BE.equivFun hy' hlt hminE hgenE'
  let kF := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (BF.equivFun.symm.trans bF))
  let kE := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (BE.equivFun.symm.trans bE))
  have hKint : kF ∈ Kint L n := hkF fun x => (mem_subfieldIntegers_iff_mem_integers F K x).trans (hBF x)
  have hweight : κ (determinant kF) = 1 := by
    apply (kappa_eq_one_iff_dvd_order F EP κ hu hker _).mpr
    have hzero : F.canonicalTopologicalData.ord (determinant kF : Lˣ) = 0 :=
      (ord_eq_zero_iff_valuation_eq_one (determinant kF)).mpr
        (CyclicRotationVanishing.valuation_det_of_mem_Kint hKint)
    rw [hzero]
    exact dvd_zero _
  have hcentral := kappa_det_eq_one_of_mem_centralizer_restrictionEmbeddingAtRank
    BFE h κ hker γ' ((isRegularSemisimple_restrictionEmbeddingAtRank BFE h γ').mp hreg)
  have hcentralE : ∀ t ∈ glCentralizer γ', (1 : Eˣ →* Circle) (determinant t) = 1 := by
    simp
  obtain ⟨hνFa, hgFa⟩ := cyclicCompactGermAdaptedCoordinates.{u,v} p F hF
    Module.finrank_pos he hπ κ μF γ kF hcentral hweight μTF νF hνF
  obtain ⟨hνEa, hgEa⟩ := cyclicCompactGermAdaptedCoordinates.{v,v} p EP hE
    Nat.one_pos he hπE 1 μE γ' kE hcentralE rfl μTE νE hνE
  have hUpperA := map_conjugatedRestrictionCentralizerMeasures ρ
    (continuous_restrictionEmbeddingAtRank F EP h BFE).measurable γ' kF kE μTF μTE hUpper
  let zF := twistedConj (MonoidHom.id _) kF⁻¹ γ
  let zE := twistedConj (MonoidHom.id _) kE⁻¹ γ'
  let δD : Dˣ := Units.mk0 (AdjoinSimple.gen L (δ : A)) (fun h => δ.ne_zero (congrArg Subtype.val h))
  let δQ : Qˣ := Units.mk0 (AdjoinSimple.gen E (δ : A)) (fun h => δ.ne_zero (congrArg Subtype.val h))
  have hδD : Units.map (algebraMap D A).toMonoidHom δD = δ := Units.ext rfl
  have hδQ : Units.map (algebraMap Q A).toMonoidHom δQ = δ := Units.ext rfl
  have hγF := multiplicationMatrix_conj_equivFun BF bF γK
  have hγE := multiplicationMatrix_conj_equivFun BE bE γK
  have hγFa : zF = Matrix.GeneralLinearGroup.toLin.symm
      (unitsConj bF (subfieldUnits L A A
        (Units.map (algebraMap D A).toMonoidHom δD * yK))) := by
    have hmF : γ = multiplicationMatrix BF γK :=
      restrictionEmbeddingAtRank_eq_multiplicationMatrix h BFE BE γK
    change kF * multiplicationMatrix BF γK * kF⁻¹ = _ at hγF
    simpa only [zF, twistedConj, MonoidHom.id_apply, inv_inv, hmF, hδD, γK] using hγF
  have hγEa : zE = Matrix.GeneralLinearGroup.toLin.symm
      (unitsConj bE (subfieldUnits E A A
        (Units.map (algebraMap Q A).toMonoidHom δQ * subfieldIntegerUnits A y'))) := by
    rw [hyK]
    change kE * multiplicationMatrix BE γK * kE⁻¹ = _ at hγE
    simpa only [zE, twistedConj, MonoidHom.id_apply, inv_inv, γ', hδQ, γK] using hγE
  have hsE : Module.finrank (⊥ : IntermediateField E A) A /
      subfieldRamificationIndex E Q = s := by
    rw [IntermediateField.finrank_bot', heE]
  obtain ⟨hr', hf, hl⟩ := howeFactorizationSimpleCompositum F K E (δ : A) hu
  obtain ⟨B', B₀', _, hB', hB₀', hmat⟩ := howeFactorizationOrdinaryLowerData F K E (δ : A)
  let R := (⊥ : IntermediateField E A) ⊔ Q
  have hlE : Module.finrank R A = l := by
    exact (congrArg (fun S : IntermediateField E A => Module.finrank S A)
      (bot_sup_eq Q)).trans hl
  let x := multiplicationMatrix B' yK
  let : Module.IsTorsionFree D M := DivisionSemiring.to_moduleIsTorsionFree
  let VF := Fin (n + 1) → L
  let : Module D VF := bF.symm.toAddEquiv.module D
  let : IsScalarTower L D VF := bF.symm.isScalarTower D
  let bD := bF.symm.toAddEquiv.linearEquiv D
  let liftF (t : ℕ) (ht : t = l * r') (g : GeneralLinear t D) : GeneralLinear (n + 1) L :=
    let b := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
    let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' b).symm
    ((θ.symm g : subfieldCommutant L D (n + 1)) : GeneralLinear (n + 1) L)
  let descentF (t : ℕ) (ht : t = l * r') (z : GeneralLinear (n + 1) L) : Prop :=
    let xD := restrictionEmbeddingAtRank B ht x
    IsRegularElliptic xD ∧
      (IsRegularSemisimple z →
        ∀ (μ : Measure (GeneralLinear (n + 1) L)) [μ.IsHaarMeasure]
          (μT : Measure (glCentralizer z)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
        μ (standardMaximalCompact L (n + 1)) = 1 →
        ∀ (ν : Measure (LeftQuotient (glCentralizer z))), IsCompatible (glCentralizer z) μ μT ν →
        (∀ a ∈ glCentralizer z, (κ.comp determinant) a = 1) →
        HasMeasuredHoweLowerRecurrence F DP hF Module.finrank_pos he
          (show 1 * (r' * l) = t by simpa only [one_mul, Nat.mul_comm] using ht.symm)
          Module.finrank_pos hπ hπD κ κ' z xD (liftF t ht) μ μT ν d c f)
  obtain ⟨htF, hRawF⟩ := hDescF B B' hB hB'
  have hPackedF : descentF (Module.finrank D VF) htF
      (Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj bF (subfieldUnits L A A
          (Units.map (algebraMap D A).toMonoidHom δD * yK)))) := by
    refine ⟨hRawF.1, ?_⟩
    intro hreg μ _ μT _ _ hμ ν hν hχ
    exact hRawF.2 hreg μ μT hμ ν hν hχ hπD c hc
  have alignF (t : ℕ) (ht : t = l * r') (z : GeneralLinear (n + 1) L) (hz : z = zF) :
      descentF t ht z → descentF (l * r') rfl zF := by
    subst t
    subst z
    exact id
  obtain ⟨hEllF, hDescF⟩ := alignF _ htF _ hγFa.symm hPackedF
  let : TopologicalSpace Q := QP.canonicalTopologicalData.topology
  let : ValuativeRel Q := QP.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField Q := QP.canonicalTopologicalData.localField
  obtain ⟨πQ, hπQ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[Q]
  let B₀ := howeBottomCompositumBasis Q
  let r₀ := Module.finrank Q R
  have hr₀ : r₀ = 1 := howeBottomCompositum_finrank Q
  let ht₀ (j : ℕ) : j = j * r₀ := by rw [hr₀, mul_one]
  let VE := Fin (m + 1) → E
  let : Module Q VE := bE.symm.toAddEquiv.module Q
  let : IsScalarTower E Q VE := bE.symm.isScalarTower Q
  let bQ := bE.symm.toAddEquiv.linearEquiv Q
  let liftE (t : ℕ) (C : Module.Basis (Fin t) R A) (g : GeneralLinear t Q) :
      GeneralLinear (m + 1) E :=
    let b := ((restrictionTowerBasis B₀ C).map bQ.symm).reindex (finCongr (ht₀ t)).symm
    let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' b).symm
    ((θ.symm g : subfieldCommutant E Q (m + 1)) : GeneralLinear (m + 1) E)
  let descentE (eE sE t : ℕ) (dE : ℤ) (hN : eE * (1 * sE) = m + 1)
      (yE : Aˣ) (z : GeneralLinear (m + 1) E) : Prop :=
    ∀ (C : Module.Basis (Fin t) R A),
    (∀ a : A, a ∈ 𝒪[A] ↔ ∀ j, C.repr a j ∈ (relativePadicField F K E R).canonicalTopologicalData.Integers) →
    let xQ := restrictionEmbeddingAtRank B₀ (ht₀ t) (multiplicationMatrix C yE)
    IsRegularElliptic xQ ∧
      (IsRegularSemisimple z →
        ∀ (μ : Measure (GeneralLinear (m + 1) E)) [μ.IsHaarMeasure]
          (μT : Measure (glCentralizer z)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
        μ (standardMaximalCompact E (m + 1)) = 1 →
        ∀ (ν : Measure (LeftQuotient (glCentralizer z))), IsCompatible (glCentralizer z) μ μT ν →
        HasMeasuredHoweLowerRecurrence EP QP hN Nat.one_pos
          (Nat.pos_of_mul_pos_right (show 0 < eE * (1 * sE) by rw [hN]; exact Nat.succ_pos m))
          (show 1 * (1 * t) = t by simp only [one_mul]) Nat.one_pos
          hπE hπQ 1 1 z xQ (liftE t C) μ μT ν dE cE (subfieldResidueDegree E Q))
  have hPackedE : descentE (subfieldRamificationIndex E Q)
      (Module.finrank (⊥ : IntermediateField E A) A / subfieldRamificationIndex E Q)
      (Module.finrank R A) (QP.canonicalTopologicalData.ord (AdjoinSimple.gen E (δ : A))) hNE
      (subfieldIntegerUnits A y')
      (Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj bE (subfieldUnits E A A
          (Units.map (algebraMap Q A).toMonoidHom δQ * subfieldIntegerUnits A y')))) := by
    intro C hC
    obtain ⟨hEll, hRec⟩ := hDescE C hC
    refine ⟨hEll, ?_⟩
    intro hreg μ _ μT _ _ hμ ν hν
    have hcE' : EP.canonicalTopologicalData.ord (cE : E) =
        -(QP.canonicalTopologicalData.ord (AdjoinSimple.gen E (δ : A))) := by rw [hdE]; exact hcE
    exact hRec hreg μ μT hμ ν hν hπQ cE hcE'
  have alignE (eE sE t : ℕ) (dE : ℤ) (hN : eE * (1 * sE) = m + 1)
      (yE : Aˣ) (z : GeneralLinear (m + 1) E)
      (heq : eE = e) (hseq : sE = s) (ht : t = l) (hdeq : dE = d) (hy : yE = yK) (hz : z = zE) :
      descentE eE sE t dE hN yE z → descentE e s l d hE yK zE := by
    subst eE
    subst sE
    subst t
    subst dE
    subst yE
    subst z
    exact id
  obtain ⟨hEllE, hDescE⟩ := alignE _ _ _ _ hNE _ _ heE hsE hlE hdE hyK hγEa.symm hPackedE B₀' hB₀'
  let eF := twistedCentralizerConj (MonoidHom.id _) γ kF⁻¹
  let eE := twistedCentralizerConj (MonoidHom.id _) γ' kE⁻¹
  let μTFa := μTF.map eF
  let μTEa := μTE.map eE
  let νFa := νF.map (twistedOrbitQuotientConj (MonoidHom.id _) γ kF⁻¹)
  let νEa := νE.map (twistedOrbitQuotientConj (MonoidHom.id _) γ' kE⁻¹)
  let : μTFa.IsHaarMeasure := eF.isHaarMeasure_map μTF
  let : μTFa.IsMulRightInvariant := isMulRightInvariant_map eF μTF
  let : μTEa.IsHaarMeasure := eE.isHaarMeasure_map μTE
  let : μTEa.IsMulRightInvariant := isMulRightInvariant_map eE μTE
  have hregFa : IsRegularSemisimple zF := by
    simpa only [zF, twistedConj, MonoidHom.id_apply, inv_inv] using
      (isRegularSemisimple_conj_iff kF⁻¹ γ).mpr hreg
  have hregEa : IsRegularSemisimple zE := by
    let : CharZero E := Algebra.charZero_of_charZero (Padic p) E
    let : FiniteDimensional E A := Module.Finite.of_basis BE
    have hregE : IsRegularSemisimple γ' :=
      (isRegularElliptic_multiplicationMatrix_of_adjoin_eq_top BE γK hgenE).isRegularSemisimple
    simpa only [zE, twistedConj, MonoidHom.id_apply, inv_inv] using
      (isRegularSemisimple_conj_iff kE⁻¹ γ').mpr hregE
  have hcentralFa (x : GeneralLinear (n + 1) L) (hx : x ∈ glCentralizer zF) :
      (κ.comp determinant) x = 1 := by
    let a : glCentralizer zF := ⟨x, hx⟩
    let b := eF.symm a
    have hb : (κ.comp determinant) b.val = 1 := hcentral b.val b.property
    have hxa : kF * b.val * kF⁻¹ = x := by
      have hh := congrArg Subtype.val (eF.apply_symm_apply a)
      change kF⁻¹⁻¹ * b.val * kF⁻¹ = x at hh
      simpa only [inv_inv] using hh
    rw [← hxa, map_mul, map_mul, map_inv, hb, mul_one, mul_inv_cancel]
  obtain ⟨μD, hμDHaar, _, μTD, hμTDHaar, hμTDright, νD,
    hμD, hνD, hMapD, gFa, gD, hgFa', hgD, hpolyF⟩ :=
    hDescF hregFa μF μTFa hμF νFa hνFa hcentralFa
  let ψ := (howeOrdinaryLowerFieldEquiv F K E (δ : A)).symm
  let φ := padicMatrixFieldEquiv MP QP ψ l
  have hMatrix (a : Aˣ) :
      restrictionEmbeddingAtRank B₀ (ht₀ l) (multiplicationMatrix B₀' a) =
        φ (multiplicationMatrix B' a) := hmat (ht₀ l) a
  let xQ := restrictionEmbeddingAtRank B₀ (ht₀ l) (multiplicationMatrix B₀' yK)
  have hxQ : xQ = φ x := hMatrix yK
  let ordinaryOutput (z : GeneralLinear l Q) : Prop :=
    HasMeasuredHoweLowerRecurrence EP QP hE Nat.one_pos he
      (show 1 * (1 * l) = l by simp only [one_mul]) Nat.one_pos hπE hπQ 1 1 zE z
      (liftE l B₀') μE μTEa νEa d cE (subfieldResidueDegree E Q)
  have hOrdinary : ordinaryOutput (φ x) := by
    rw [← hxQ]
    exact hDescE hregEa μE μTEa hμE νEa hνEa
  obtain ⟨μQ, hμQHaar, _, μTQ, hμTQHaar, hμTQright, νQ,
    hμQ, hνQ, hMapQ, gEa, gQ, hgEa', hgQ, hpolyE⟩ := hOrdinary
  let : FiniteDimensional M A := Module.Finite.of_basis B'
  have hlpos : 0 < l := Module.finrank_pos
  have hregular : IsRegularSemisimple x := by
    let : CharZero M := Algebra.charZero_of_charZero (Padic p) M
    have hδM : (δ : A) ∈ M :=
      (show D ≤ M from le_sup_right) (IntermediateField.mem_adjoin_simple_self L (δ : A))
    have hyM := (howeFactorizationLowerRegularity.{u,v,v} L A M δ yK hδM hgen).1
    exact (isRegularElliptic_multiplicationMatrix_of_adjoin_eq_top B' yK hyM).isRegularSemisimple
  have hslope : x ∈ compactSlopeSet l 1 1 := by
    apply multiplicationMatrixSlope p MP K B' yK 1 1
    rw [Units.val_one, map_one, K.canonicalTopologicalData.ord_one, Nat.cast_one, one_mul, zero_add]
    exact ord_subfieldIntegerUnit F K y
  let : MeasurableSpace (GeneralLinear l QP.Carrier) := heckeGeneralLinearMeasurable QP l
  let : BorelSpace (GeneralLinear l QP.Carrier) := heckeGeneralLinearBorel QP l
  let eT := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) x
  let η := twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) x
  let μM := μQ.map φ.symm
  let μTM := μTQ.map eT.symm
  let νM := νQ.map η.symm
  let : μM.IsHaarMeasure := φ.symm.isHaarMeasure_map μQ
  let : μTM.IsHaarMeasure := eT.symm.isHaarMeasure_map μTQ
  let : μTM.IsMulRightInvariant := isMulRightInvariant_map eT.symm μTQ
  obtain ⟨hμM, hνM, hgM⟩ :=
    ordinaryCompactGermTransportAtPositiveRank MP QP ψ hlpos hπM hπQ μQ hμQ
      x hregular hslope μTQ νQ hνQ
  have hLower := howeFactorizationRecurrenceMeasureMatching p F EP DP MP QP R A
    h (rfl : l * r' = l * r') (ht₀ l) BFE BE B B' B₀ B₀' bF bE
    φ yK zF zE hregular hMatrix μTFa μTEa μTD μTQ hUpperA hMapD hMapQ
  have hGF : gFa = gF :=
    cyclicCompactGermUniqueness.{u,v,v} F hF Module.finrank_pos he hπ κ
      μF μF zF νFa d c c hc hc gFa gF hgFa' (hgFa d c gF hgF)
  have hGE : gEa = gE :=
    cyclicCompactGermUniqueness.{v,v,v} EP hE Nat.one_pos he hπE 1
      μE μE zE νEa d cE cE hcE hcE gEa gE hgEa' (hgEa d cE gE hgE)
  have hRank : ((n + 1 : ℕ) : ℤ) = (r : ℤ) * (m + 1 : ℕ) := by
    exact_mod_cast h.trans (Nat.mul_comm (m + 1) r)
  rw [hGF, hRank] at hpolyF
  rw [hGE, hf] at hpolyE
  exact ⟨B', hB', hEllF, μD, hμDHaar, μM, inferInstance, μTD, hμTDHaar, hμTDright,
    μTM, inferInstance, inferInstance, νD, νM, hμD, hμM, hνD, hνM, hLower,
    gD, gQ, hgD, hgM gQ hgQ, fun j => ⟨hpolyF j, hpolyE j⟩⟩

#check HoweFactorizationMatchedCompactGermDescentStatement.{u,v}

end Fields

end Langlands.BaseChange
