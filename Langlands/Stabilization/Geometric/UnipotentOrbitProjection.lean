import Langlands.Stabilization.Geometric.UnramifiedProductNormalization
import Langlands.Stabilization.Geometric.UnipotentCentralLifts
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit

/-! # Projecting a unipotent orbital measure through a central extension -/

noncomputable section

open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory Topology TopologicalSpace Set
open scoped Classical NNReal ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open OrbitalLift

/-- A homomorphism carrying a conjugacy class injectively to a conjugacy
class, with enough lifts to induce all conjugations on the image. -/
structure OrbitProjection {L M : Type u} [Group L] [Group M]
    [TopologicalSpace L] [TopologicalSpace M] (x : L) (e : L →* M) : Prop where
  continuous : Continuous e
  lifts : ∀ g : M, ∃ l : L, ∀ t, g⁻¹ * e t * g = e (l⁻¹ * t * l)
  injective : InjOn e {a | IsConj x a}

namespace OrbitProjection

private theorem measurable_of_cover {Q M : Type u} [TopologicalSpace Q] [SigmaCompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {p : Q → M} (hp : Continuous p)
    (hi : Function.Injective p) : MeasurableEmbedding p := by
  refine ⟨hi, hp.measurable, ?_⟩
  intro s hs
  have he : p '' s = ⋃ n, (fun a : compactCovering Q n => p a) '' (Subtype.val ⁻¹' s) := by
    ext y
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering a
      exact ⟨n, ⟨a, hn⟩, ha, rfl⟩
    · rintro ⟨n, a, ha, rfl⟩
      exact ⟨a.val, ha, rfl⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  let := isCompact_iff_compactSpace.mp (isCompact_compactCovering Q n)
  have h : IsClosedEmbedding (fun a : compactCovering Q n => p a) :=
    (hp.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
  exact h.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hs)

variable {L M : Type u} [Group L] [Group M] [TopologicalSpace L] [TopologicalSpace M]
    [IsTopologicalGroup L] [IsTopologicalGroup M] [T2Space L] [T2Space M]
    [LocallyCompactSpace L] [LocallyCompactSpace M]
    [SecondCountableTopology L] [SecondCountableTopology M]
    [MeasurableSpace L] [MeasurableSpace M] [BorelSpace L] [BorelSpace M]
    {x : L} {e : L →* M} (h : OrbitProjection x e) (hc : ConjugacyMeasureStatement.{u})

include h hc in
/-- The scalar is common to all tests, and no measurability condition on
the tests is needed for this comparison of Bochner integrals. -/
theorem eval (m : QuotientMeasure x) (n : QuotientMeasure (e x)) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : M → ℂ, m.eval (f ∘ e) = ((c : ℝ) : ℂ) * n.eval f := by
  let K := twistedCentralizer (MonoidHom.id L) x
  let := borel (LeftQuotient K)
  have : BorelSpace (LeftQuotient K) := ⟨rfl⟩
  have : m.ν.Regular := m.regular
  have : SigmaCompactSpace (LeftQuotient K) := by
    apply isSigmaCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (Quotient.mk_surjective (s := QuotientGroup.rightRel K))]
    exact isSigmaCompact_range continuous_quot_mk
  have : SigmaFinite m.ν := inferInstance
  let p := twistedOrbitFunction (MonoidHom.id L) x id
  have hp : Continuous p := by
    apply continuous_quot_lift
    change Continuous (fun a : L => a⁻¹ * x * a)
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have ha (a : LeftQuotient K) : IsConj x (p a) := by
    induction a using Quotient.inductionOn with
    | h g => exact isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]; rfl⟩
  have he : MeasurableEmbedding (e ∘ p) :=
    measurable_of_cover (h.continuous.comp hp) fun a b hab =>
      (m.orbit_embedding hc).injective (h.injective (ha a) (ha b) hab)
  have hm : m.onLevi e = m.ν.map (e ∘ p) :=
    Measure.map_map h.continuous.measurable hp.measurable
  have : SigmaFinite (m.onLevi e) := by rw [hm]; exact he.sigmaFinite_map
  have : SigmaFinite n.image := n.sigmaFinite_image hc
  have hs : ∀ᵐ a ∂m.onLevi e, IsConj (e x) a := by
    rw [hm]
    apply he.ae_map_iff.mpr
    filter_upwards with a
    obtain ⟨g, hg⟩ := isConj_iff.mp (ha a)
    exact isConj_iff.mpr ⟨e g, by rw [Function.comp_apply, ← hg, map_mul, map_mul, map_inv]⟩
  obtain ⟨c, hμ, hc'⟩ := (hc (e x) (m.onLevi e)
    (m.onLevi_invariant e hc h.continuous.measurable h.lifts)).1 hs n.image
      (n.image_nonzero hc) (n.image_invariant hc) (n.image_orbit hc)
  refine ⟨c, hc'.mpr (m.onLevi_nonzero e hc h.continuous.measurable), fun f => ?_⟩
  have hf : (∫ a, f a ∂m.onLevi e) = m.eval (f ∘ e) := by
    rw [hm, he.integral_map]
    unfold QuotientMeasure.eval orbitalIntegral twistedOrbitalIntegral
    congr 1
    funext a
    exact Quotient.inductionOn a fun _ => rfl
  rw [← hf, hμ, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, n.image_eval hc]

end OrbitProjection

namespace GlobalCentralExtension

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {H G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H} {S : Finset (Place F)}
    (q : GlobalCentralExtension H G)
    (hh : ∀ x : Y.Domain S, q.pointsAt S x.1 x.2.val ∈ Z.domain S (q.indicesAt S x.1))

/-- Projection on the height subgroups when the central data are compatible. -/
def onHeight (j : H.Indices S) : Y.domain S j →* Z.domain S (q.indicesAt S j) :=
  ((q.pointsAt S j).comp (Y.domain S j).subtype).codRestrict _ (fun x => hh ⟨j,x⟩)

theorem orbitProjection (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (j : H.Indices S) (x : Y.domain S j)
    (hx : ∀ v : S, ((H.localGroup v.val).component (j v)).Unipotent (x.val v)) :
    OrbitProjection x (q.onHeight hh j) where
  continuous := by
    have hc : Continuous (q.pointsAt S j) :=
      continuous_pi fun v => (Component.continuous_onPoints
        ((q.localExtension v.val).map (j v))).comp (continuous_apply v)
    exact (hc.comp continuous_subtype_val).subtype_mk _
  lifts g := by
    obtain ⟨a, ha⟩ := q.pointsAt_surjective S j g.val
    obtain ⟨z, hz, he⟩ := Y.heightCorrection hS j a
    refine ⟨⟨a * z, he⟩, fun t => Subtype.ext ?_⟩
    change g.val⁻¹ * q.pointsAt S j t.val * g.val =
      q.pointsAt S j ((a * z)⁻¹ * t.val * (a * z))
    have hz' : (a * z)⁻¹ * t.val * (a * z) = a⁻¹ * t.val * a := by
      calc
        _ = z⁻¹ * ((a⁻¹ * t.val * a) * z) := by simp only [mul_inv_rev, mul_assoc]
        _ = _ := by rw [Subgroup.mem_center_iff.mp hz, inv_mul_cancel_left]
    rw [hz', map_mul, map_mul, map_inv, ha]
  injective := by
    intro a ha b hb he
    obtain ⟨g, rfl⟩ := isConj_iff.mp ha
    obtain ⟨k, rfl⟩ := isConj_iff.mp hb
    apply Subtype.ext
    funext v
    exact (q.localExtension v.val).eq_of_unipotent (j v)
      ((hx v).conj (g.val v)) ((hx v).conj (k.val v)) (congrFun (congrArg Subtype.val he) v)

end GlobalCentralExtension

end Langlands.Stabilization.Geometric
