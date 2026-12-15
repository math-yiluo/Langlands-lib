import Langlands.Endoscopy.SplitTwist
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Quotient chart and orbital integral for a two-factor exchange -/

noncomputable section
open MeasureTheory Topology
namespace Langlands.Endoscopy.splitTwist
open TraceFormula QuotientIntegration

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H]
  (τ : H ≃ₜ* G) (δ : G × H)

local notation "θ" => splitTwist τ.toMulEquiv
local notation "D" => norm τ.toMulEquiv δ
local notation "C" => twistedCentralizer θ δ
local notation "Z" => twistedCentralizer (MonoidHom.id G) D

/-- Keep the first conjugator coordinate and read the first coordinate of the orbit. -/
def ambientChart : G × H ≃ₜ G × G where
  toFun p := (p.1, p.1⁻¹ * δ.1 * τ p.2)
  invFun p := (p.1, τ.symm (δ.1⁻¹ * p.1 * p.2))
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem ambientChart_mul (c : C) (x : G × H) :
    ambientChart τ δ (c.val * x) = (c.val.1 * x.1, (ambientChart τ δ x).2) :=
  Prod.ext rfl (congrArg Prod.fst (twistedConj_left_mul θ δ c x))

private def quotientCoordinates : LeftQuotient C → LeftQuotient Z × G :=
  descend C (fun x => (leftQuotientMap Z x.1, (ambientChart τ δ x).2)) (by
    intro c x
    have hs := congrArg Prod.snd (ambientChart_mul τ δ c x)
    refine Prod.ext ((leftQuotient_mk_eq_mk_iff Z _ _).mpr ?_)
      hs
    change x.1 * (c.val.1 * x.1)⁻¹ ∈ Z
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact (Z).inv_mem (centralizerEquiv τ.toMulEquiv δ c).property)

variable [IsTopologicalGroup H]

private theorem isHomeomorph_quotientCoordinates : IsHomeomorph (quotientCoordinates τ δ) := by
  let P := Prod.map (leftQuotientMap Z) (id : G → G)
  have hp : IsOpenQuotientMap P :=
    (leftQuotient_isOpenQuotientMap Z).prodMap (IsOpenQuotientMap.id (X := G))
  have hc : quotientCoordinates τ δ ∘ leftQuotientMap C = P ∘ ambientChart τ δ := rfl
  refine ⟨(leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff.mpr
    (by rw [hc]; exact hp.continuous.comp (ambientChart τ δ).continuous), ?_, ?_, ?_⟩
  · apply IsOpenMap.of_comp (leftQuotient_isOpenQuotientMap C).continuous
      (leftQuotient_isOpenQuotientMap C).surjective
    rw [hc]
    exact hp.isOpenMap.comp (ambientChart τ δ).isOpenMap
  · intro q r
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap C).surjective q
    obtain ⟨y, rfl⟩ := (leftQuotient_isOpenQuotientMap C).surjective r
    intro he
    let z : Z := ⟨y.1 * x.1⁻¹, (leftQuotient_mk_eq_mk_iff Z _ _).mp (congrArg Prod.fst he)⟩
    let c := (centralizerEquiv τ.toMulEquiv δ).symm z
    have hy : y = c.val * x := by
      apply (ambientChart τ δ).injective
      rw [ambientChart_mul]
      have hs := (congrArg Prod.snd he).symm
      exact Prod.ext (inv_mul_cancel_right y.1 x.1).symm hs
    apply (leftQuotient_mk_eq_mk_iff C _ _).mpr
    rw [hy, mul_inv_cancel_right]
    exact c.property
  · exact Function.Surjective.of_comp (g := leftQuotientMap C)
      (by rw [hc]; exact hp.surjective.comp (ambientChart τ δ).surjective)

/-- The left quotient splits into an ordinary conjugacy quotient and a free coordinate. -/
def quotientChart : LeftQuotient C ≃ₜ LeftQuotient Z × G :=
  (isHomeomorph_quotientCoordinates τ δ).homeomorph _

@[simp] theorem quotientChart_mk (x : G × H) :
    quotientChart τ δ (leftQuotientMap C x) = (leftQuotientMap Z x.1, x.1⁻¹ * δ.1 * τ x.2) := rfl

/-- Reconstruct a pair from its norm `g` and first coordinate `a`. -/
def fibre (g a : G) : G × H := (a, τ.symm (a⁻¹ * g))

theorem orbit_in_chart (f : G × H → ℂ) (q : LeftQuotient Z) (a : G) :
    twistedOrbitFunction θ δ f ((quotientChart τ δ).symm (q, a)) =
      twistedOrbitFunction (MonoidHom.id G) D (fun g => f (fibre τ g a)) q := by
  obtain ⟨x, hx⟩ := (leftQuotient_isOpenQuotientMap C).surjective
    ((quotientChart τ δ).symm (q, a))
  have hp := (congrArg (quotientChart τ δ) hx).trans
    ((quotientChart τ δ).apply_symm_apply (q, a))
  rw [quotientChart_mk] at hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rw [← hx]
  change f (x⁻¹ * δ * θ x) = f (fibre τ (x.1⁻¹ * D * x.1) _)
  rw [← norm_twistedConj τ.toMulEquiv x δ]
  have hr (b : G × H) : f b = f (fibre τ (norm τ.toMulEquiv b) b.1) := by
    change f b = f (b.1, τ.symm (b.1⁻¹ * (b.1 * τ b.2)))
    simp
  exact hr (twistedConj θ x δ)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Integrate along the free coordinate of a split norm fibre, for compatible measures. -/
theorem orbitalIntegral_fibre
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    (νδ : Measure (LeftQuotient C))
    (ν : Measure (LeftQuotient Z)) (μ : Measure G) [SFinite ν] [SFinite μ]
    (h : MeasurePreserving (quotientChart τ δ).symm (ν.prod μ) νδ)
    (f : G × H → ℂ) (hint : Integrable (twistedOrbitFunction θ δ f) νδ) :
    twistedOrbitalIntegral θ δ νδ f =
      orbitalIntegral D ν (fun g => ∫ a, f (fibre τ g a) ∂μ) := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← h.integral_comp (quotientChart τ δ).symm.toMeasurableEquiv.measurableEmbedding]
  refine (integral_prod _ (h.integrable_comp_of_integrable hint)).trans ?_
  apply integral_congr_ae
  filter_upwards with q
  refine Quotient.inductionOn q fun x => ?_
  simp only [Function.comp_apply, orbit_in_chart, twistedOrbitFunction_mk]

end Langlands.Endoscopy.splitTwist
