import Langlands.Covering.KazhdanPatterson.KPTameCyclicNonelliptic

/-! # Unramified local data for cyclic unit transfer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (IsUniformizingElement)
open BaseChange LocalClassField ValuativeRel CharZeroLocalField Langlands.Unramified
open private equalRamification from Langlands.Covering.KazhdanPatterson.KPTameCyclicNonelliptic

private def unramifiedFacts (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] : Prop :=
  (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
  ∀ κ : Fˣ →* Circle, κ.ker = normSubgroup F E →
    Continuous κ ∧ (∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1) ∧
    Nat.card (IsLocalRing.ResidueField 𝒪[E]) =
      Nat.card (IsLocalRing.ResidueField 𝒪[F]) ^ Module.finrank F E ∧
    ∃ (ϖ : 𝒪[F]) (ϖ' : 𝒪[E]), Irreducible ϖ ∧ Irreducible ϖ' ∧ (ϖ' : E) = algebraMap F E ϖ

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{0} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

private theorem padicFacts : unramifiedFacts F.Carrier E.Carrier := by
  rintro ⟨π, hπ⟩ κ hκ
  let T := F.canonicalTopologicalData
  let S := E.canonicalTopologicalData
  have he := equalRamification F E π hπ
  refine ⟨continuous_kappa_of_unramified F E κ he hκ, ?_,
    T.residueCardinality_eq_pow_finrank S he, ?_⟩
  · intro a ha
    have hmem : a ∈ T.unitSubgroup :=
      (Valuation.mem_unitGroup_iff F.Carrier (valuation F.Carrier) a).2 ha
    have ho := (ClassFieldTheory.Local.mem_unitSubgroup_iff_ord_eq_zero F T a).1 hmem
    apply (kappa_eq_one_iff_dvd_order F E κ he hκ a).mpr
    rw [ho]
    exact dvd_zero _
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F.Carrier]
    exact ⟨ϖ, T.relativeIntegerMap S ϖ, hϖ, T.irreducible_relativeIntegerMap S he hϖ, rfl⟩

private theorem suppliedFacts (T : F.TopologicalData) (S : E.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    unramifiedFacts F.Carrier E.Carrier := by
  rw [T.eq_of_same_padicField F.canonicalTopologicalData,
    S.eq_of_same_padicField E.canonicalTopologicalData]
  exact padicFacts F E

end Padic

private theorem extensionFacts {p : ℕ} [Fact p.Prime] (P : PadicField.{0} p)
    (T : P.TopologicalData) (L : Type) [Field L] [Algebra P.Carrier L]
    [FiniteDimensional P.Carrier L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (h : letI := T.topology; Continuous (algebraMap P.Carrier L)) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    unramifiedFacts P.Carrier L := by
  let := Algebra.compHom L (algebraMap (Padic p) P.Carrier)
  let : IsScalarTower (Padic p) P.Carrier L := IsScalarTower.of_algebraMap_eq' rfl
  let := FiniteDimensional.trans (Padic p) P.Carrier L
  let Q := PadicField.ofField (p := p) L
  let S : Q.TopologicalData := LocalField.suppliedPadicExtension T L h
  exact @suppliedFacts p _ P Q (inferInstance : Algebra P.Carrier L)
    (inferInstance : IsScalarTower (Padic p) P.Carrier L)
    (inferInstance : FiniteDimensional P.Carrier L) T S

/-- Consequences of the uniformizer, norm kernel and integral coordinate hypotheses
for unramified cyclic unit matching. -/
def KPTameCyclicUnramified (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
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
    ValuativeExtension F E ∧ IsModuleTopology F E ∧ Continuous κ ∧
      (∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1) ∧ ResidueRigidity.IsIntegralBasis b ∧
      Nat.card (IsLocalRing.ResidueField 𝒪[E]) = Nat.card (IsLocalRing.ResidueField 𝒪[F]) ^ d ∧
      ∃ (ϖ : 𝒪[F]) (ϖ' : 𝒪[E]), Irreducible ϖ ∧ Irreducible ϖ' ∧ (ϖ' : E) = algebraMap F E ϖ

set_option maxHeartbeats 1200000 in
theorem kpTameCyclicUnramified (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] : KPTameCyclicUnramified F := by
  intro E _ _ _ _ _ _ _ hπ d _ _ _ σ _ κ hκ b hb
  let hv : ValuativeExtension F E := ⟨fun x y => by
    rw [(valuation E).vle_iff_le, (valuation F).vle_iff_le]
    exact (Valuation.HasExtension.val_isEquiv_comap (vR := valuation F)
      (vA := valuation E) x y).symm⟩
  let ht := kpFactorModuleTopology F E
  have hc : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have facts : unramifiedFacts F E :=
    @extensionFacts _ _ (padicField F) (topologicalData F) E _ (inferInstance : Algebra F E)
      (inferInstance : FiniteDimensional F E) _ _ _ hc
  obtain ⟨hcont, hu, hq, hϖ⟩ := facts hπ κ hκ
  refine ⟨hv, ht, hcont, hu, ⟨hb, ?_⟩, hq, hϖ⟩
  intro x
  change valuation E (algebraMap F E x) ≤ 1 ↔ valuation F x ≤ 1
  rw [← (valuation E).vle_one_iff, ← (valuation F).vle_one_iff,
    ← map_one (algebraMap F E), ValuativeExtension.vle_iff_vle]

end Langlands.KazhdanPatterson
