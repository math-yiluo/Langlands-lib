import Langlands.BaseChange.CyclicInductionMinimalGermStep
import Langlands.BaseChange.CyclicInductionPrincipalUnitFactor
import Langlands.BaseChange.CyclicInductionGermParameters
import Langlands.BaseChange.HoweFactorizationSimultaneousMinimality

/-! # Reduction of the cyclic germ comparison to principal units -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear BushnellKutzko IntermediateField JacquetLanglands LocalClassField MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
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

/-- Coefficient comparison at primitive principal units in a multiplication chart,
with the base field and the field of the multiplication chart fixed. -/
def CyclicInductionPrincipalGerms : Prop :=
  ∀ [Algebra L A] [IsScalarTower (Padic p) L A]
    [FiniteDimensional L A],
  ∀ (E : IntermediateField L A) [IsGalois L E],
    let EP := intermediatePadicField F K E
    F.canonicalTopologicalData.ramificationIndex = EP.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : Lˣ →* Circle), Continuous κ → κ.ker = normSubgroup L E →
    ∀ (z : Aˣ), L⟮(z : A)⟯ = ⊤ → valuation A ((z : A) - 1) < 1 →
    let r := Module.finrank L E
    ∀ {N m : ℕ} (h : N = m * r)
      (B : Module.Basis (Fin r) L E) (B' : Module.Basis (Fin m) E A),
    (∀ a : E, a ∈ 𝒪[E] ↔ ∀ i, B.repr a i ∈ 𝒪[L]) →
    (∀ a : A, a ∈ 𝒪[A] ↔ ∀ i, B'.repr a i ∈ 𝒪[E]) →
    ∀ (τ : Gal(E/L)), IsCyclicAlgebra τ r →
    ∀ (e₀ : E), LocalField.residueNormalizedAbsoluteValue E e₀ = 1 →
    τ e₀ = (-1) ^ (m * (r - 1)) * e₀ →
    let x := multiplicationMatrix B' z
    let ρ := restrictionEmbeddingAtRank B h
    let xF := ρ x
    let hF : 1 * (r * m) = N := by rw [one_mul, Nat.mul_comm, h]
    let hE : 1 * (1 * m) = m := by simp only [one_mul]
    IsRegularSemisimple xF →
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {πE : 𝒪[E]} (hπE : Irreducible πE)
      (μF : Measure (GeneralLinear N L)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear m E)) [μE.IsHaarMeasure],
    μF (standardMaximalCompact L N) = 1 → μE (standardMaximalCompact E m) = 1 →
    ∀ (μTF : Measure (glCentralizer xF)) [μTF.IsHaarMeasure] [μTF.IsMulRightInvariant]
      (μTE : Measure (glCentralizer x)) [μTE.IsHaarMeasure] [μTE.IsMulRightInvariant],
    μTF.map Subtype.val = μTE.map (fun t : glCentralizer x => ρ t.val) →
    ∀ (νF : Measure (LeftQuotient (glCentralizer xF))) (νE : Measure (LeftQuotient (glCentralizer x))),
    IsCompatible (glCentralizer xF) μF μTF νF → IsCompatible (glCentralizer x) μE μTE νE →
    ∀ (gF gE : m.Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,v} F hF Module.finrank_pos Nat.one_pos hπ κ μF xF νF 0 1 gF →
    IsCyclicCompactGermExpansion.{v,v} EP hE Nat.one_pos Nat.one_pos hπE 1 μE x νE 0 1 gE →
    ∀ β, inductionTransferFactor B κ τ e₀ x * gF β = gE β

/-- Reduction at a prescribed reduced slope. The comparison is needed only for
principal units over fields generated by potential minimal factors of `z`. -/
def CyclicInductionGermReductionStatement : Prop :=
  ∀ [Algebra L A] [IsScalarTower (Padic p) L A]
    [FiniteDimensional L A],
  ∀ (E : IntermediateField L A) [IsGalois L E],
    let EP := intermediatePadicField F K E
    F.canonicalTopologicalData.ramificationIndex = EP.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : Lˣ →* Circle), Continuous κ → κ.ker = normSubgroup L E →
    ∀ (z : Aˣ), L⟮(z : A)⟯ = ⊤ →
    (∀ δ y : Aˣ, z = δ * y → valuation A ((y : A) - 1) < 1 →
      CyclicInductionPrincipalGerms (intermediatePadicField F K L⟮(δ : A)⟯) K) →
    let r := Module.finrank L E
    ∀ {n m : ℕ}, n + 1 < p →
    ∀ (h : n + 1 = (m + 1) * r)
      (BFE : Module.Basis (Fin r) L E) (BE : Module.Basis (Fin (m + 1)) E A),
    (∀ x : E, x ∈ 𝒪[E] ↔ ∀ i, BFE.repr x i ∈ 𝒪[L]) →
    (∀ x : A, x ∈ 𝒪[A] ↔ ∀ i, BE.repr x i ∈ 𝒪[E]) →
    ∀ (σ : Gal(E/L)), IsCyclicAlgebra σ r →
    ∀ (e₀ : E), LocalField.residueNormalizedAbsoluteValue E e₀ = 1 →
    σ e₀ = (-1) ^ ((m + 1) * (r - 1)) * e₀ →
    let γ' := multiplicationMatrix BE z
    let ρ := restrictionEmbeddingAtRank BFE h
    let γ := ρ γ'
    IsRegularSemisimple γ →
    ∀ {e s : ℕ} (d : ℤ) (he : 0 < e) (hF : e * (r * s) = n + 1) (hE : e * (1 * s) = m + 1),
    Int.gcd (e : ℤ) d = 1 → EP.canonicalTopologicalData.ord (determinant γ' : E) = d * (s : ℤ) →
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
    ∀ β, inductionTransferFactor BFE κ σ e₀ γ' * gF β = gE β

omit [Algebra L A] [IsScalarTower (Padic p) L A] [FiniteDimensional L A] in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem cyclicInductionGermReduction : CyclicInductionGermReductionStatement.{u,v} F K := by
  classical
  intro _ _ _ E _ EP hu κ hκ hker z hgen lower r n m hp h BFE BE hBFE hBE σ hσ e₀ he₀ heig
  have hm : Module.finrank E A = m + 1 := by simpa using Module.finrank_eq_card_basis BE
  have hn : Module.finrank L A = n + 1 := by
    rw [← Module.finrank_mul_finrank L E A, hm, mul_comm, h]
  have ht := isUnit_subfieldRamificationIndex_of_finrank_lt F K (hn.trans_lt hp)
  obtain ⟨δ, y, y', hz, hyy', hy, hy', ⟨N, a, hN, hδ⟩, hmin, hminE, heE, hdE⟩ :=
    howeFactorizationSimultaneousMinimality F EP K hu ht z
  let yK := subfieldIntegerUnits A y
  let D := L⟮(δ : A)⟯
  let M := E ⊔ D
  let Q := E⟮(δ : A)⟯
  let DP := intermediatePadicField F K D
  let QP := relativePadicField F K E Q
  have hyval : valuation A ((yK : A) - 1) < 1 :=
    (subfieldMaximalIdeal_iff_valuation_lt_one F K ((y : subfieldIntegers L A) - 1)).mp hy
  have ih : CyclicInductionPrincipalGerms DP K := lower δ yK hz hyval
  subst z
  intro γ' ρ γ hreg e s d he hF hE hcop ha
  let zD := AdjoinSimple.gen L (δ : A)
  let zQ := AdjoinSimple.gen E (δ : A)
  let d₀ := DP.canonicalTopologicalData.ord zD
  let e₁ := subfieldRamificationIndex L D
  have horders : QP.canonicalTopologicalData.ord zQ = d₀ := by
    have hvD := subfieldNormalizedValuation_eq_padicOrd F DP zD
      (fun hh => δ.ne_zero (congrArg Subtype.val hh))
    have hvQ := subfieldNormalizedValuation_eq_padicOrd EP QP zQ
      (fun hh => δ.ne_zero (congrArg Subtype.val hh))
    exact WithTop.coe_injective (hvQ.symm.trans (hdE.symm.trans hvD))
  have hms : e * s = m + 1 := by simpa only [one_mul] using hE
  have hs : 0 < s := Nat.pos_of_mul_pos_left (hms.symm ▸ Nat.succ_pos m : 0 < e * s)
  obtain ⟨-, hdet, hden, -⟩ := howeFactorizationDeterminantOrder p F K E _ δ y hu rfl hmin
    (m + 1) (Module.finrank M A) BE (Module.finBasis M A)
  have heq : e = e₁ := (cyclicGermParameters_of_detOrder hms hs ha hcop).2.trans hden
  subst e
  have hd : d = d₀ := by
    change (e₁ : ℤ) * EP.canonicalTopologicalData.ord (determinant γ' : E) =
      ((m + 1 : ℕ) : ℤ) * d₀ at hdet
    rw [ha, ← hms, Nat.cast_mul] at hdet
    apply mul_left_cancel₀ (show (e₁ : ℤ) * (s : ℤ) ≠ 0 from
      mul_ne_zero (by exact_mod_cast he.ne') (by exact_mod_cast hs.ne'))
    linear_combination hdet
  have hsEq : s = Module.finrank E A / e₁ := by rw [hm, ← hms, Nat.mul_div_cancel_left _ he]
  subst d s
  intro π hπ πE hπE c cE hc hcE μF _ μE _ hμF hμE μTF _ _ μTE _ _ hUpper νF νE hνF hνE
    gF gE hgF hgE
  refine cyclicInductionMinimalGermStep F K E hu κ hκ hker δ y y' hy hy' hyy'.symm hgen
    N a hN hδ hmin hminE heE.symm horders hp h hF hE BFE BE hBFE hBE σ hσ e₀ he₀ heig hreg
    hπ hπE c cE hc hcE μF μE hμF hμE μTF μTE hUpper νF νE hνF hνE gF gE hgF hgE ?_
  intro B B' hB hB' τ hτ a₀ ha₀ heig' x t ρ' xD hD hM hx πD hπD πM hπM
  let : CharZero D := Algebra.charZero_of_charZero (Padic p) D
  let : FiniteDimensional D A := FiniteDimensional.right L D A
  have hgen' := (howeFactorizationLowerRegularity.{u,v,v} L A D δ yK
    (IntermediateField.mem_adjoin_simple_self L _) hgen).1
  let M' : IntermediateField D A := IntermediateField.extendScalars (show D ≤ M from le_sup_right)
  let : IsGalois D M' := howeCompositum_isGalois E D
  let : IsModuleTopology L D := PadicField.padicTowerModuleTopology p F DP
  have hκ' : Continuous (κ.comp (normUnits L D)) := hκ.comp ResidueRigidity.continuous_normUnits
  have hu' := howeCompositum_ramificationIndex_eq F K E D hu
  have hker' := howeFactorizationNormCharacter p F K E D κ hu hker
  exact ih M' hu' _ hκ' hker' yK hgen' hyval rfl B B' hB hB' τ hτ a₀ ha₀ heig'
    hx.isRegularSemisimple hπD hπM


end Langlands.BaseChange
