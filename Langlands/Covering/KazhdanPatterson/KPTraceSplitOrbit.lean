import Langlands.Covering.KazhdanPatterson.KPTraceOrbitProduct
import Langlands.TraceFormula.FullFactorTwistedOrbital

/-! # Factoring orbits after removing a direct factor -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "C" => twistedCentralizer (MonoidHom.id _)

variable {A Y G : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (E : A × Y ≃ₜ* G) (δ : Y) (γ : G) (he : γ = E (1, δ))

/-- The quotient function transported to the group with the extra factor. -/
def kpTraceFullOrbit (F : LeftQuotient (C δ) → ℂ) : LeftQuotient (C γ) → ℂ :=
  F ∘ (fullFactorOrbitQuotient E (MonoidHom.id G) (MonoidHom.id Y) (fun _ _ => rfl) δ γ he).symm

theorem kpTraceFullOrbit_mk (F : LeftQuotient (C δ) → ℂ) (g : G) :
    kpTraceFullOrbit E δ γ he F (Quotient.mk _ g) = F (Quotient.mk _ (E.symm g).2) := by
  let e := fullFactorOrbitQuotient E (MonoidHom.id G) (MonoidHom.id Y) (fun _ _ => rfl) δ γ he
  apply congrArg F
  apply e.injective
  rw [e.apply_symm_apply, fullFactorOrbitQuotient_mk, leftQuotient_mk_eq_mk_iff]
  generalize hg : E.symm g = p
  have hg' : g = E p := (E.symm_apply_eq.mp hg)
  rw [hg', ← map_inv, ← map_mul, mem_twistedCentralizer_fullFactor E (MonoidHom.id G)
    (MonoidHom.id Y) (fun _ _ => rfl) δ γ he, Subgroup.mem_prod]
  simp

variable [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {m : ℕ} {H : Fin m → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    (D : (∀ i, H i) × J ≃ₜ* G)

local notation "x" => Prod.fst (D.symm γ)
local notation "y" => Prod.snd (D.symm γ)

set_option maxHeartbeats 1000000 in
include he in
/-- For products on the full group, the quotient integral on the second factor
uses a fixed complementary quotient measure. -/
theorem kpTraceSplitOrbit (μ : Measure Y) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (M : Measure (C δ)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (C δ))) (hc : IsCompatible (C δ) μ M ν)
    (μi : ∀ i, Measure (H i)) [∀ i, (μi i).IsHaarMeasure]
    (Mi : ∀ i, Measure (C (x i))) [∀ i, (Mi i).IsHaarMeasure] [∀ i, (Mi i).IsMulRightInvariant]
    (νi : ∀ i, Measure (LeftQuotient (C (x i)))) (hi : ∀ i, IsCompatible (C (x i)) (μi i) (Mi i) (νi i))
    (hcomm : ∀ i, ∀ a b : C (x i), a * b = b * a) :
    ∃ νJ : Measure (LeftQuotient (C y)), ∀ (f : ∀ i, LeftQuotient (C (x i)) → ℂ)
      (φ : LeftQuotient (C y) → ℂ) (F : LeftQuotient (C δ) → ℂ),
      (∀ g, F (Quotient.mk _ (E.symm g).2) = (∏ i, f i (Quotient.mk _ ((D.symm g).1 i))) *
        φ (Quotient.mk _ (D.symm g).2)) →
      (∫ q, F q ∂ν) = (∏ i, ∫ q, f i q ∂νi i) * ∫ q, φ q ∂νJ := by
  let α : Measure A := Measure.haar
  have hC := isClosed_twistedCentralizer (MonoidHom.id Y) continuous_id δ
  let : LocallyCompactSpace (C δ) := hC.locallyCompactSpace
  let : SecondCountableTopology (C δ) := TopologicalSpace.Subtype.secondCountableTopology (C δ : Set Y)
  let : BorelSpace (C δ) := Subtype.borelSpace (· ∈ C δ)
  let : BorelSpace (C γ) := Subtype.borelSpace (· ∈ C γ)
  have h := isCompatible_fullFactor E (MonoidHom.id G) (MonoidHom.id Y)
    (fun _ _ => rfl) δ γ he hC α μ M ν hc
  let N := fullFactorCentralizerMeasure E (MonoidHom.id G) (MonoidHom.id Y)
    (fun _ _ => rfl) δ γ he α M
  have : N.IsHaarMeasure := by
    unfold N
    rw [fullFactorCentralizerMeasure_eq_map]
    exact ContinuousMulEquiv.isHaarMeasure_map _ _
  have := E.isHaarMeasure_map (α.prod μ)
  have := isMulRightInvariant_map E (α.prod μ)
  let e := fullFactorOrbitQuotient E (MonoidHom.id G) (MonoidHom.id Y) (fun _ _ => rfl) δ γ he
  obtain ⟨νJ, hp⟩ := kpTraceOrbitProduct D γ ((α.prod μ).map E) N (ν.map e) h μi Mi νi hi hcomm
  refine ⟨νJ, fun f φ F hF => ?_⟩
  have hmain := hp f φ (kpTraceFullOrbit E δ γ he F) (fun g => by rw [kpTraceFullOrbit_mk, hF])
  refine Eq.trans ?_ hmain
  rw [show ν.map e = ν.map e.toMeasurableEquiv from rfl, integral_map_equiv]
  simp [kpTraceFullOrbit, e]

end Langlands.KazhdanPatterson
