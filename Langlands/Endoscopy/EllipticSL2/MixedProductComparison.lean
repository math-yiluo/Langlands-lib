import Langlands.Endoscopy.EllipticSL2.MixedProductOrbits
import Langlands.Endoscopy.EllipticSL2.RealProductOrbitalImage

/-! # Simultaneous comparison on real and p-adic orbit quotients -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

private theorem mapDomain_onto {X Y : Type*} (e : X ≃ Y) (q : Y →₀ ℂ) :
    ∃ p : X →₀ ℂ, p.mapDomain e = q := by
  refine ⟨q.mapDomain e.symm, ?_⟩
  rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  {Y P : I → Type} (D : ∀ i, Presentation (radicands r d i) (Y i) (P i))

abbrev LiftedTarget (d : K) (Y : I → Type) (S : Finset (FinitePlace K)) :=
  (∀ i, Y i) × TorusTests d S

def down (S : Finset (FinitePlace K)) : LiftedTarget d Y S ≃ Target r d S :=
  Equiv.prodCongr (transport D).symm (Equiv.refl _)

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {N : Choices d S} (O : Quotients N) (σ : Sheets d W) [Fintype I]
  (R : (I → groupTests) → globalSamples r S d W → ℂ)
  (τ : globalSamples r S d W → ∀ i, P i)

def sourceRow (x : Source I S) (v : Row d W) : ℂ :=
  finiteOrbital O σ x.2 v * R x.1 (index r v)

def targetRow (y : LiftedTarget d Y S) (v : Row d W) : ℂ :=
  finiteRead σ y.2 v * read D y.1 (τ (index r v))

def LiftedAgreement (l : Source I S →₀ ℂ) (q : LiftedTarget d Y S →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ (sourceRow r O σ R) l =
    Finsupp.linearCombination ℂ (targetRow r D σ τ) q

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (b : globalSamples r S d W → Pairs (radicands r d))
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  (l : Source I S →₀ ℂ)

abbrev GenuineAgreement := LiftedAgreement r (genuine _) O σ
  (root a t ν (globalSamples_regular r S d W) (roots ∘ b)) (roots ∘ b)

abbrev AuxiliaryAgreement := LiftedAgreement r (classicalTests hρ) O σ
  (auxiliary a t ν ρ χ θ s (globalSamples_regular r S d W) (units ∘ b)) (units ∘ b)

def compareTarget (S : Finset (FinitePlace K)) :
    LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S ≃
      LiftedTarget d (fun i => realAuxiliaryTests (ρ i)) S :=
  Equiv.prodCongr (compare hρ) (Equiv.refl (TorusTests d S))

omit [Fintype I] [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))] in
theorem down_compareTarget :
    down r (d := d) (classicalTests hρ) S ∘ compareTarget r hρ S =
      ⇑(down r (genuine (radicands r d)) S) := by
  funext y
  refine Prod.ext ?_ rfl
  funext i
  change (realAuxiliaryTestsEquiv (hρ i)).symm (realTestComparison (hρ i) (y.1 i)) =
    (realGenuineTestsEquiv _).symm (y.1 i)
  simp [realTestComparison]

include hχ hθ in
theorem auxiliary_iff_genuine
    (q : LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) :
    AuxiliaryAgreement r O σ a t ν b hρ χ θ s l (q.mapDomain (compareTarget r hρ S)) ↔
      GenuineAgreement r O σ a t ν b l q := by
  unfold AuxiliaryAgreement GenuineAgreement LiftedAgreement
  rw [Finsupp.linearCombination_mapDomain]
  apply cancel_rows (fun v => character ρ (b (index r v)))
  · intro x v
    rw [sourceRow, sourceRow, auxiliary_eq _ _ _ _ _ _ _ hχ hθ b, mul_assoc]
  · intro y v
    change finiteRead σ y.2 v * read (classicalTests hρ) (compare hρ y.1) (units (b (index r v))) =
      finiteRead σ y.2 v * read (genuine _) y.1 (roots (b (index r v))) * _
    rw [read_compare, mul_assoc]

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i z h, CompatibleOrbits (μ i) (dt i) (ν i z h))
  (hb : ∀ v, project (genuine _) (roots (b v)) = v.val)

omit [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
theorem liftedAgreement_iff
    (hτ : ∀ v, project D (τ v) = v.val)
    (hR : ∀ f v, R f v = regular μ dt (realLambda ∘ a) t (globalSamples r S d W) f v *
      (weight D (τ v) : ℂ)) (q : LiftedTarget d Y S →₀ ℂ) :
    LiftedAgreement r D O σ R τ l q ↔
      RegularAgreement r N a t μ dt W l (q.mapDomain (down r D S)) := by
  rw [← orbitalAgreement_iff r O σ, OrbitalAgreement, Finsupp.linearCombination_mapDomain]
  apply cancel_rows (fun v => weight D (τ (index r v)))
  · intro x v
    rw [sourceRow, orbitalRows, hR, mul_assoc]
  · intro y v
    have hy := read_transport D ((transport D).symm y.1) (τ (index r v))
    rw [Equiv.apply_symm_apply, hτ] at hy
    rw [targetRow, hy, Function.comp_apply, sheetRows, mul_assoc]
    rfl

include hu hν hb in
theorem genuineAgreement_iff
    (q : LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ) :
    GenuineAgreement r O σ a t ν b l q ↔
      RegularAgreement r N a t μ dt W l (q.mapDomain (down r (genuine _) S)) :=
  liftedAgreement_iff r (genuine _) O σ _ _ a t l μ dt hb
    (root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν _ hb) q

include hu hν hb hχ hθ in
theorem auxiliaryAgreement_iff
    (q : LiftedTarget d (fun i => realAuxiliaryTests (ρ i)) S →₀ ℂ) :
    AuxiliaryAgreement r O σ a t ν b hρ χ θ s l q ↔
      RegularAgreement r N a t μ dt W l (q.mapDomain (down r (classicalTests hρ) S)) := by
  obtain ⟨p, rfl⟩ := mapDomain_onto (compareTarget r hρ S) q
  simp only [← Finsupp.mapDomain_comp, down_compareTarget]
  exact (auxiliary_iff_genuine r O σ a t ν b hρ χ θ s hχ hθ l p).trans
    (genuineAgreement_iff r O σ a t ν b l μ dt hu hν hb p)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
