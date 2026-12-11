import Langlands.BaseChange.CompactJacquetLeviSlopeChart
import Langlands.BaseChange.KappaRefinedConstantTermTensor

/-! # Product-Levi integrals on slope chambers -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory
open scoped BigOperators

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The product of the regular slope saturations in the outer blocks. -/
def compactJacquetProductSaturation : Set (B.Levi F) :=
  Set.univ.pi (fun i => compactJacquetSlopeSaturation (F := F) (S i))

/-- The product of the regular Levi slope chambers of the inner block shapes. -/
def compactJacquetProductChamber : Set (∀ i, (S i).Levi F) :=
  Set.univ.pi (fun i => compactJacquetRegularLeviChamber (F := F) (S i))

variable (κ : Fˣ →* Circle) (hκ : Continuous κ)
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
  [∀ i, MeasurableSpace ((S i).Levi F)]
  (μ : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) F))
  (ν : ∀ i, Measure ((S i).Levi F)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
  (Θ : ∀ i : Fin B.length, GeneralLinear (B.size i) F → ℂ)
  (Ξ : ∀ i, (S i).Levi F → ℂ)

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

/-- Block chamber identities for all tests extend to the product chamber identity
for arbitrary Levi tests, with integrability on both product regions. -/
def CompactJacquetProductChamberStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    [∀ i, MeasurableSpace ((S i).Levi F)]
    (μ : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) F)) (ν : ∀ i, Measure ((S i).Levi F))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (Θ : ∀ i : Fin B.length, GeneralLinear (B.size i) F → ℂ) (Ξ : ∀ i, (S i).Levi F → ℂ) : Prop :=
  (∀ (i : Fin B.length) (g : SchwartzBruhat (GeneralLinear (B.size i) F)),
    let L (x : GeneralLinear (B.size i) F) := g x * Θ i x
    let R (m : (S i).Levi F) := kappaParabolicConstantTerm F (S i) κ hκ g m * Ξ i m
    let A := compactJacquetSlopeSaturation (F := F) (S i)
    let C := compactJacquetRegularLeviChamber (F := F) (S i)
    IntegrableOn L A (μ i) ∧ IntegrableOn R C (ν i) ∧
      (∫ x in A, L x ∂μ i) = ∫ m in C, R m ∂ν i) →
  ∀ g : SchwartzBruhat (B.Levi F),
    let L (x : B.Levi F) := g x * ∏ i, Θ i (x i)
    let R (m : ∀ i, (S i).Levi F) := kappaRefinedConstantTerm F B S κ g m * ∏ i, Ξ i (m i)
    let A := compactJacquetProductSaturation (F := F) B S
    let C := compactJacquetProductChamber (F := F) B S
    IntegrableOn L A (Measure.pi μ) ∧ IntegrableOn R C (Measure.pi ν) ∧
      (∫ x in A, L x ∂Measure.pi μ) = ∫ m in C, R m ∂Measure.pi ν

set_option maxHeartbeats 1000000 in
theorem compactJacquetProductChamberIntegrals :
    CompactJacquetProductChamberStatement B S κ hκ μ ν Θ Ξ := by
  classical
  intro h g
  let M := B.Levi F
  let N := ∀ i, (S i).Levi F
  let μA := (Measure.pi μ).restrict (compactJacquetProductSaturation (F := F) B S)
  let νC := (Measure.pi ν).restrict (compactJacquetProductChamber (F := F) B S)
  let L : SchwartzBruhat M →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun g x => g x * ∏ i, Θ i (x i)
      map_add' := fun a b => by ext x; exact add_mul _ _ _
      map_smul' := fun c a => by ext x; exact mul_assoc _ _ _ }
  let R : SchwartzBruhat M →ₗ[ℂ] (N → ℂ) :=
    { toFun := fun g m => kappaRefinedConstantTermLinear F B S κ hκ g m * ∏ i, Ξ i (m i)
      map_add' := fun a b => by ext m; rw [map_add, Pi.add_apply, add_mul]; rfl
      map_smul' := fun c a => by ext m; rw [map_smul, Pi.smul_apply]; exact mul_assoc _ _ _ }
  change Integrable (L g) μA ∧ Integrable (R g) νC ∧
    (∫ x, L g x ∂μA) = ∫ m, R g m ∂νC
  have hg : g ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor
      (X := fun i : Fin B.length => GeneralLinear (B.size i) F))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hg using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨f, rfl⟩ := hf
    let φ (i : Fin B.length) (x : GeneralLinear (B.size i) F) := f i x * Θ i x
    let ψ (i : Fin B.length) (m : (S i).Levi F) :=
      kappaParabolicConstantTerm F (S i) κ hκ (f i) m * Ξ i m
    have hl (x : M) : L (SchwartzBruhat.piTensor f) x = ∏ i, φ i (x i) := by
      change (∏ i, f i (x i)) * (∏ i, Θ i (x i)) = _
      exact (Finset.prod_mul_distrib).symm
    have hr (m : N) : R (SchwartzBruhat.piTensor f) m = ∏ i, ψ i (m i) := by
      change kappaRefinedConstantTerm F B S κ (SchwartzBruhat.piTensor f) m *
        (∏ i, Ξ i (m i)) = _
      rw [kappaRefinedConstantTermTensor F B S κ hκ f m, ← Finset.prod_mul_distrib]
    have hμ : μA = Measure.pi (fun i => (μ i).restrict (compactJacquetSlopeSaturation (S i))) :=
      Measure.restrict_pi_pi _ _
    have hν : νC = Measure.pi (fun i => (ν i).restrict (compactJacquetRegularLeviChamber (S i))) :=
      Measure.restrict_pi_pi _ _
    rw [funext hl, funext hr, hμ, hν]
    refine ⟨Integrable.fintype_prod_dep (fun i => (h i (f i)).1),
      Integrable.fintype_prod_dep (fun i => (h i (f i)).2.1), ?_⟩
    rw [integral_fintype_prod_eq_prod φ, integral_fintype_prod_eq_prod ψ]
    exact Finset.prod_congr rfl fun i _ => (h i (f i)).2.2
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    refine ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, ?_⟩
    calc
      (∫ x, (L a + L b) x ∂μA) = (∫ x, L a x ∂μA) + (∫ x, L b x ∂μA) :=
        integral_add ha.1 hb.1
      _ = (∫ m, R a m ∂νC) + (∫ m, R b m ∂νC) := congrArg₂ (· + ·) ha.2.2 hb.2.2
      _ = ∫ m, (R a + R b) m ∂νC := (integral_add ha.2.1 hb.2.1).symm
  | smul c a _ ha =>
    rw [map_smul, map_smul]
    refine ⟨ha.1.smul c, ha.2.1.smul c, ?_⟩
    calc
      (∫ x, (c • L a) x ∂μA) = c • (∫ x, L a x ∂μA) := integral_smul c (L a)
      _ = c • (∫ m, R a m ∂νC) := congrArg (c • ·) ha.2.2
      _ = ∫ m, (c • R a) m ∂νC := (integral_smul c (R a)).symm

end Langlands.BaseChange
