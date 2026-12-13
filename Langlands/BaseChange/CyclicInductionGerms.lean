import Langlands.BaseChange.CyclicInductionPrincipalGerms

/-! # Cyclic germ comparison in multiplication coordinates -/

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

/-- The coefficient identity for a primitive element at its reduced determinant slope. -/
def CyclicInductionGermsStatement : Prop :=
  ∀ [Algebra L A] [IsScalarTower (Padic p) L A]
    [FiniteDimensional L A],
  ∀ (E : IntermediateField L A) [IsGalois L E],
    let EP := intermediatePadicField F K E
    F.canonicalTopologicalData.ramificationIndex = EP.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : Lˣ →* Circle), Continuous κ → κ.ker = normSubgroup L E →
    ∀ (z : Aˣ), L⟮(z : A)⟯ = ⊤ →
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
theorem cyclicInductionGerms : CyclicInductionGermsStatement.{u,v} F K := by
  classical
  intro _ _ _ E _ EP hu κ hκ hker z hgen r n m hp h BFE BE hBFE hBE σ hσ e₀ he₀ heig
  have hm : Module.finrank E A = m + 1 := by simpa using Module.finrank_eq_card_basis BE
  have hn : Module.finrank L A = n + 1 := by
    rw [← Module.finrank_mul_finrank L E A, hm, mul_comm, h]
  have lower : ∀ δ y : Aˣ, z = δ * y → valuation A ((y : A) - 1) < 1 →
      CyclicInductionPrincipalGerms (intermediatePadicField F K L⟮(δ : A)⟯) K := by
    intro δ _ _ _
    let D := L⟮(δ : A)⟯
    have hD : Module.finrank D A < p := by
      refine lt_of_le_of_lt ?_ (hn.trans_lt hp)
      rw [← Module.finrank_mul_finrank L D A]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    let algD : Algebra D A := inferInstance
    let towD : IsScalarTower (Padic p) D A := inferInstance
    let finD : FiniteDimensional D A := inferInstance
    intro alg tower fin
    exact @cyclicInductionPrincipalGerms p _ (intermediatePadicField F K D) K
      algD towD finD hD alg tower fin
  exact cyclicInductionGermReduction F K E hu κ hκ hker z hgen lower hp h BFE BE hBFE hBE σ hσ
    e₀ he₀ heig

end Langlands.BaseChange
