import Langlands.Stabilization.Geometric.LeviOrbitProduct

/-! # Product measures and orbital integrals on the central height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory Topology Langlands.Induction
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric.OrbitalLift

section Transport

variable {ι : Type*} [Fintype ι] {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
    [∀ i, SecondCountableTopology (G i)] {x : H} {y : ∀ i, G i}

local instance orbitMeasurableSpace {A : Type*} [Group A] [TopologicalSpace A] (a : A) :
    MeasurableSpace (OrbitSpace a) := borel _

local instance orbitBorelSpace {A : Type*} [Group A] [TopologicalSpace A] (a : A) :
    BorelSpace (OrbitSpace a) := ⟨rfl⟩

local instance orbitSnd {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SecondCountableTopology A] (a : A) : SecondCountableTopology (OrbitSpace a) :=
  leftQuotient_secondCountableTopology _

local instance orbitLC {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] (a : A) : LocallyCompactSpace (OrbitSpace a) := by
  have := leftQuotient_t2Space _ (isClosed_centralizer_id a)
  exact leftQuotient_locallyCompactSpace _

local instance orbitT2 {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] (a : A) : T2Space (OrbitSpace a) :=
  leftQuotient_t2Space _ (isClosed_centralizer_id a)

variable (e : OrbitSpace x ≃ₜ ∀ i, OrbitSpace (y i))
    (ρ : H → ∀ i, G i)
    (m : ∀ i, QuotientMeasure (y i))

/-- Transfer the product measure along the equivariant homeomorphism of orbit spaces. -/
def quotientProduct (he : ∀ g, e (Quotient.mk _ g) = fun i => Quotient.mk _ (ρ g i))
    (hm : ∀ g h i, ρ (g * h) i = ρ g i * ρ h i) : QuotientMeasure x := by
  let μ := fun i => (m i).ν
  have hreg : ∀ i, (μ i).Regular := fun i => (m i).regular
  have hσ : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  refine ⟨(Measure.pi μ).map e.symm, ?_, ?_, ?_⟩
  · apply (Measure.map_ne_zero_iff e.symm.measurable.aemeasurable).2
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Measure.measure_univ_eq_zero.not.mpr (m i).nonzero
  · have : (Measure.pi μ).Regular := regular_of_isFiniteMeasureOnCompacts _
    exact Measure.Regular.map e.symm
  · intro g
    have hcont : Continuous (quotientRight (twistedCentralizer (MonoidHom.id H) x) g) :=
      (continuous_id.mul_const g).quotient_map' _
    refine ⟨hcont.measurable, ?_⟩
    let R := fun i => quotientRight (twistedCentralizer (MonoidHom.id (G i)) (y i)) (ρ g i)
    have hi := measurePreserving_pi μ μ (f := R) (fun i => (m i).invariant (ρ g i))
    have hcomp : quotientRight (twistedCentralizer (MonoidHom.id H) x) g ∘ e.symm =
        e.symm ∘ (fun a i => R i (a i)) := by
      funext p
      obtain ⟨q, rfl⟩ := e.surjective p
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      apply e.injective
      rw [Homeomorph.apply_symm_apply]
      refine Quotient.inductionOn q ?_
      intro b
      change e (Quotient.mk _ (b * g)) = _
      rw [he, he]
      funext i
      rw [hm]
      rfl
    rw [Measure.map_map hcont.measurable e.symm.measurable, hcomp,
      ← Measure.map_map e.symm.measurable hi.measurable, hi.map_eq]

variable (he : ∀ g, e (Quotient.mk _ g) = fun i => Quotient.mk _ (ρ g i))
    (hm : ∀ g h i, ρ (g * h) i = ρ g i * ρ h i)

theorem quotientProduct_preserving :
    MeasurePreserving e (quotientProduct e ρ m he hm).ν (Measure.pi fun i => (m i).ν) := by
  refine ⟨e.measurable, ?_⟩
  change ((Measure.pi fun i => (m i).ν).map e.symm).map e = _
  rw [Measure.map_map e.measurable e.symm.measurable]
  simp

theorem integral_quotientProduct (Φ : ∀ i, OrbitSpace (y i) → ℂ) :
    (∫ q, ∏ i, Φ i (e q i) ∂(quotientProduct e ρ m he hm).ν) =
      ∏ i, ∫ q, Φ i q ∂(m i).ν := by
  have hreg : ∀ i, (m i).ν.Regular := fun i => (m i).regular
  have hσ : ∀ i, SigmaFinite (m i).ν := fun i => inferInstance
  rw [(quotientProduct_preserving e ρ m he hm).integral_comp e.measurableEmbedding
    (fun p => ∏ i, Φ i (p i))]
  exact integral_fintype_prod_eq_prod Φ

theorem integrable_quotientProduct (Φ : ∀ i, OrbitSpace (y i) → ℂ)
    (h : ∀ i, Integrable (Φ i) (m i).ν) :
    Integrable (fun q => ∏ i, Φ i (e q i)) (quotientProduct e ρ m he hm).ν := by
  have hreg : ∀ i, (m i).ν.Regular := fun i => (m i).regular
  have hσ : ∀ i, SigmaFinite (m i).ν := fun i => inferInstance
  exact (quotientProduct_preserving e ρ m he hm).integrable_comp_of_integrable
    (Integrable.fintype_prod_dep h)

end Transport

open Ordinary.RationalTest GeometricTests
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology place_secondCountable place_locallyCompact
  component_secondCountable orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (x : W.domain V j)
    (m : ∀ v : V, QuotientMeasure (x.val v))

/-- On a central height domain, use the product of the local quotient measures
under the homeomorphism of centralizer quotients. -/
def productMeasure : QuotientMeasure x :=
  quotientProduct (orbitProduct hV x) (fun g => g.val) m (orbitProduct_mk hV x)
    (fun _ _ _ => rfl)

variable (f : ∀ v : V, ((M.localGroup v.val).component (j v)).points → ℂ)

theorem orbitFunction_product :
    twistedOrbitFunction (MonoidHom.id _) x (fun g => ∏ v, f v (g.val v)) =
      fun q => ∏ v, twistedOrbitFunction (MonoidHom.id _) (x.val v) (f v)
        (orbitProduct hV x q v) := by
  funext q
  exact Quotient.inductionOn q fun _ => rfl

theorem orbitalIntegral_product :
    orbitalIntegral x (productMeasure hV x m).ν (fun g => ∏ v, f v (g.val v)) =
      ∏ v, orbitalIntegral (x.val v) (m v).ν (f v) := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [orbitFunction_product hV]
  exact integral_quotientProduct (orbitProduct hV x) (fun g => g.val) m
    (orbitProduct_mk hV x) (fun _ _ _ => rfl)
    (fun v => twistedOrbitFunction (MonoidHom.id _) (x.val v) (f v))

theorem integrable_product
    (h : ∀ v, Integrable (twistedOrbitFunction (MonoidHom.id _) (x.val v) (f v)) (m v).ν) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) x (fun g => ∏ v, f v (g.val v)))
      (productMeasure hV x m).ν := by
  rw [orbitFunction_product hV]
  exact integrable_quotientProduct (orbitProduct hV x) (fun g => g.val) m
    (orbitProduct_mk hV x) (fun _ _ _ => rfl) _ h

end Langlands.Stabilization.Geometric.OrbitalLift
